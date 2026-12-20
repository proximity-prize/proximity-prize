import ProximityPrize.SubmissionLower.Device7039

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD9Device1 : Device := ⟨⟨135,185,53,53,18,35,366⟩, 25000000, 18⟩
private theorem w16ProjectionD9Device1_count : triStatsFast 185 53 53 18 = (109098, 11489946, 3596814) := by decide +kernel
private theorem w16ProjectionD9Device1_rank_0 : triRankChunk 135 53 53 18 70 116 0 = 327647 := by decide +kernel
private theorem w16ProjectionD9Device1_rank_1 : triRankChunk 135 53 53 18 70 46 327647 = 2950946 := by decide +kernel
private theorem w16ProjectionD9Device1_rank_2 : triRankChunk 135 53 53 18 46 0 2950946 = 4329260 := by decide +kernel
private theorem w16ProjectionD9Device1_rank : triRankFastB 135 185 53 53 18 = 4329260 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 70 + 116 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device1_rank_0]
  rw [show 116 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device1_rank_1]
  exact w16ProjectionD9Device1_rank_2
private def cML_w16ProjectionD9Device1_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 437, 456, 475, 494, 513, 531, 548, 564, 579, 593, 606, 618, 629, 639, 648, 656, 663, 669, 674, 678, 681, 683]
private def rIL_w16ProjectionD9Device1_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675]
private theorem cMF_w16ProjectionD9Device1_right : cFastB 53 53 18 238 53 53 = 684 := by decide +kernel
private theorem root_w16ProjectionD9Device1_right : Nat.sqrt 684 = 26 := by decide +kernel
private theorem cm_w16ProjectionD9Device1_right : buildCMid 53 53 18 238 (nmin (185 + 1) 53) 0 = cML_w16ProjectionD9Device1_right := by decide +kernel
private theorem rl_w16ProjectionD9Device1_right : buildRInf 35 684 200 1 = rIL_w16ProjectionD9Device1_right := by decide +kernel
private theorem w16ProjectionD9Device1_right_0 : pluckerChunk 185 53 53 18 238 35 26 cML_w16ProjectionD9Device1_right rIL_w16ProjectionD9Device1_right 684 26 265 0 0 = (240107, 9084200) := by decide +kernel
private theorem w16ProjectionD9Device1_right_1 : pluckerChunk 185 53 53 18 238 35 26 cML_w16ProjectionD9Device1_right rIL_w16ProjectionD9Device1_right 684 26 239 240107 9084200 = (1578431, 63623554) := by decide +kernel
private theorem w16ProjectionD9Device1_right_2 : pluckerChunk 185 53 53 18 238 35 26 cML_w16ProjectionD9Device1_right rIL_w16ProjectionD9Device1_right 684 26 213 1578431 63623554 = (3445677, 165001297) := by decide +kernel
private theorem w16ProjectionD9Device1_right_3 : pluckerChunk 185 53 53 18 238 35 26 cML_w16ProjectionD9Device1_right rIL_w16ProjectionD9Device1_right 684 26 187 3445677 165001297 = (4852875, 277875019) := by decide +kernel
private theorem w16ProjectionD9Device1_right_4 : pluckerChunk 185 53 53 18 238 35 26 cML_w16ProjectionD9Device1_right rIL_w16ProjectionD9Device1_right 684 26 161 4852875 277875019 = (5797689, 378150805) := by decide +kernel
private theorem w16ProjectionD9Device1_right_5 : pluckerChunk 185 53 53 18 238 35 26 cML_w16ProjectionD9Device1_right rIL_w16ProjectionD9Device1_right 684 26 135 5797689 378150805 = (6280200, 441792790) := by decide +kernel
private theorem w16ProjectionD9Device1_right_6 : pluckerChunk 185 53 53 18 238 35 26 cML_w16ProjectionD9Device1_right rIL_w16ProjectionD9Device1_right 684 26 109 6280200 441792790 = (6365664, 455137850) := by decide +kernel
private theorem w16ProjectionD9Device1_right_7 : pluckerChunk 185 53 53 18 238 35 26 cML_w16ProjectionD9Device1_right rIL_w16ProjectionD9Device1_right 684 26 83 6365664 455137850 = (6365664, 455137850) := by decide +kernel
private theorem w16ProjectionD9Device1_right_8 : pluckerChunk 185 53 53 18 238 35 26 cML_w16ProjectionD9Device1_right rIL_w16ProjectionD9Device1_right 684 26 57 6365664 455137850 = (6365664, 455137850) := by decide +kernel
private theorem w16ProjectionD9Device1_right_9 : pluckerChunk 185 53 53 18 238 35 26 cML_w16ProjectionD9Device1_right rIL_w16ProjectionD9Device1_right 684 26 31 6365664 455137850 = (6365664, 455137850) := by decide +kernel
private theorem w16ProjectionD9Device1_right_10 : pluckerChunk 185 53 53 18 238 35 26 cML_w16ProjectionD9Device1_right rIL_w16ProjectionD9Device1_right 684 26 5 6365664 455137850 = (6365664, 455137850) := by decide +kernel
private theorem w16ProjectionD9Device1_right_11 : pluckerChunk 185 53 53 18 238 35 26 cML_w16ProjectionD9Device1_right rIL_w16ProjectionD9Device1_right 684 5 0 6365664 455137850 = (6365664, 455137850) := by decide +kernel
private theorem w16ProjectionD9Device1_right : pluckerUGFast 185 53 53 18 238 35 = (6365664, 455137850) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device1_right root_w16ProjectionD9Device1_right cm_w16ProjectionD9Device1_right rl_w16ProjectionD9Device1_right
  rw [show 53 + 238 = 26 + 265 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_right_0]
  rw [show 265 = 26 + 239 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_right_1]
  rw [show 239 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_right_2]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_right_3]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_right_4]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_right_5]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_right_6]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_right_7]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_right_8]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_right_9]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_right_10]
  exact w16ProjectionD9Device1_right_11
private def cML_w16ProjectionD9Device1_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 437, 456, 475, 494, 513, 531, 548, 564, 579, 593, 606, 618, 629, 639, 648, 656, 663, 669, 674, 678, 681, 683]
private def rIL_w16ProjectionD9Device1_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677]
private theorem cMF_w16ProjectionD9Device1_left : cFastB 53 53 18 238 53 53 = 684 := by decide +kernel
private theorem root_w16ProjectionD9Device1_left : Nat.sqrt 684 = 26 := by decide +kernel
private theorem cm_w16ProjectionD9Device1_left : buildCMid 53 53 18 238 (nmin (185 + 1) 53) 0 = cML_w16ProjectionD9Device1_left := by decide +kernel
private theorem rl_w16ProjectionD9Device1_left : buildRInf 18 684 200 1 = rIL_w16ProjectionD9Device1_left := by decide +kernel
private theorem w16ProjectionD9Device1_left_0 : pluckerChunk 185 53 53 18 238 18 26 cML_w16ProjectionD9Device1_left rIL_w16ProjectionD9Device1_left 684 26 265 0 0 = (269500, 5614160) := by decide +kernel
private theorem w16ProjectionD9Device1_left_1 : pluckerChunk 185 53 53 18 238 18 26 cML_w16ProjectionD9Device1_left rIL_w16ProjectionD9Device1_left 684 26 239 269500 5614160 = (1789996, 41702955) := by decide +kernel
private theorem w16ProjectionD9Device1_left_2 : pluckerChunk 185 53 53 18 238 18 26 cML_w16ProjectionD9Device1_left rIL_w16ProjectionD9Device1_left 684 26 213 1789996 41702955 = (3966258, 122017171) := by decide +kernel
private theorem w16ProjectionD9Device1_left_3 : pluckerChunk 185 53 53 18 238 18 26 cML_w16ProjectionD9Device1_left rIL_w16ProjectionD9Device1_left 684 26 187 3966258 122017171 = (5684468, 229771649) := by decide +kernel
private theorem w16ProjectionD9Device1_left_4 : pluckerChunk 185 53 53 18 238 18 26 cML_w16ProjectionD9Device1_left rIL_w16ProjectionD9Device1_left 684 26 161 5684468 229771649 = (6940294, 341100815) := by decide +kernel
private theorem w16ProjectionD9Device1_left_5 : pluckerChunk 185 53 53 18 238 18 26 cML_w16ProjectionD9Device1_left rIL_w16ProjectionD9Device1_left 684 26 135 6940294 341100815 = (7733736, 431960701) := by decide +kernel
private theorem w16ProjectionD9Device1_left_6 : pluckerChunk 185 53 53 18 238 18 26 cML_w16ProjectionD9Device1_left rIL_w16ProjectionD9Device1_left 684 26 109 7733736 431960701 = (8067958, 478749481) := by decide +kernel
private theorem w16ProjectionD9Device1_left_7 : pluckerChunk 185 53 53 18 238 18 26 cML_w16ProjectionD9Device1_left rIL_w16ProjectionD9Device1_left 684 26 83 8067958 478749481 = (8095424, 483249566) := by decide +kernel
private theorem w16ProjectionD9Device1_left_8 : pluckerChunk 185 53 53 18 238 18 26 cML_w16ProjectionD9Device1_left rIL_w16ProjectionD9Device1_left 684 26 57 8095424 483249566 = (8095424, 483249566) := by decide +kernel
private theorem w16ProjectionD9Device1_left_9 : pluckerChunk 185 53 53 18 238 18 26 cML_w16ProjectionD9Device1_left rIL_w16ProjectionD9Device1_left 684 26 31 8095424 483249566 = (8095424, 483249566) := by decide +kernel
private theorem w16ProjectionD9Device1_left_10 : pluckerChunk 185 53 53 18 238 18 26 cML_w16ProjectionD9Device1_left rIL_w16ProjectionD9Device1_left 684 26 5 8095424 483249566 = (8095424, 483249566) := by decide +kernel
private theorem w16ProjectionD9Device1_left_11 : pluckerChunk 185 53 53 18 238 18 26 cML_w16ProjectionD9Device1_left rIL_w16ProjectionD9Device1_left 684 5 0 8095424 483249566 = (8095424, 483249566) := by decide +kernel
private theorem w16ProjectionD9Device1_left : pluckerUGFast 185 53 53 18 238 18 = (8095424, 483249566) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device1_left root_w16ProjectionD9Device1_left cm_w16ProjectionD9Device1_left rl_w16ProjectionD9Device1_left
  rw [show 53 + 238 = 26 + 265 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_left_0]
  rw [show 265 = 26 + 239 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_left_1]
  rw [show 239 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_left_2]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_left_3]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_left_4]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_left_5]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_left_6]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_left_7]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_left_8]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_left_9]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device1_left_10]
  exact w16ProjectionD9Device1_left_11
theorem w16ProjectionD9Device1_ok : proved 2601 2750 w16ProjectionD9Device1 := by
  change skewCheck 2601 2750 25000000 18 ⟨135,185,53,53,18,35,366⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device1_count w16ProjectionD9Device1_rank w16ProjectionD9Device1_left w16ProjectionD9Device1_right (by decide +kernel)

def w16ProjectionD9Device2 : Device := ⟨⟨121,166,48,48,20,28,306⟩, 25000000, 20⟩
private theorem w16ProjectionD9Device2_count : triStatsFast 166 48 48 20 = (87087, 8240785, 2675778) := by decide +kernel
private theorem w16ProjectionD9Device2_rank_0 : triRankChunk 121 48 48 20 70 97 0 = 335295 := by decide +kernel
private theorem w16ProjectionD9Device2_rank_1 : triRankChunk 121 48 48 20 70 27 335295 = 2719972 := by decide +kernel
private theorem w16ProjectionD9Device2_rank_2 : triRankChunk 121 48 48 20 27 0 2719972 = 3085463 := by decide +kernel
private theorem w16ProjectionD9Device2_rank : triRankFastB 121 166 48 48 20 = 3085463 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 70 + 97 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device2_rank_0]
  rw [show 97 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device2_rank_1]
  exact w16ProjectionD9Device2_rank_2
private def cML_w16ProjectionD9Device2_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 419, 438, 456, 473, 489, 504, 518, 531, 543, 554, 564, 573, 581, 588, 594, 599, 603, 606, 608]
private def rIL_w16ProjectionD9Device2_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588]
private theorem cMF_w16ProjectionD9Device2_right : cFastB 48 48 20 214 48 48 = 609 := by decide +kernel
private theorem root_w16ProjectionD9Device2_right : Nat.sqrt 609 = 24 := by decide +kernel
private theorem cm_w16ProjectionD9Device2_right : buildCMid 48 48 20 214 (nmin (166 + 1) 48) 0 = cML_w16ProjectionD9Device2_right := by decide +kernel
private theorem rl_w16ProjectionD9Device2_right : buildRInf 28 609 200 1 = rIL_w16ProjectionD9Device2_right := by decide +kernel
private theorem w16ProjectionD9Device2_right_0 : pluckerChunk 166 48 48 20 214 28 24 cML_w16ProjectionD9Device2_right rIL_w16ProjectionD9Device2_right 609 26 236 0 0 = (219359, 6764127) := by decide +kernel
private theorem w16ProjectionD9Device2_right_1 : pluckerChunk 166 48 48 20 214 28 24 cML_w16ProjectionD9Device2_right rIL_w16ProjectionD9Device2_right 609 26 210 219359 6764127 = (1436289, 47947243) := by decide +kernel
private theorem w16ProjectionD9Device2_right_2 : pluckerChunk 166 48 48 20 214 28 24 cML_w16ProjectionD9Device2_right rIL_w16ProjectionD9Device2_right 609 26 184 1436289 47947243 = (2892930, 121836943) := by decide +kernel
private theorem w16ProjectionD9Device2_right_3 : pluckerChunk 166 48 48 20 214 28 24 cML_w16ProjectionD9Device2_right rIL_w16ProjectionD9Device2_right 609 26 158 2892930 121836943 = (3937883, 201897469) := by decide +kernel
private theorem w16ProjectionD9Device2_right_4 : pluckerChunk 166 48 48 20 214 28 24 cML_w16ProjectionD9Device2_right rIL_w16ProjectionD9Device2_right 609 26 132 3937883 201897469 = (4571152, 266720955) := by decide +kernel
private theorem w16ProjectionD9Device2_right_5 : pluckerChunk 166 48 48 20 214 28 24 cML_w16ProjectionD9Device2_right rIL_w16ProjectionD9Device2_right 609 26 106 4571152 266720955 = (4799298, 295760919) := by decide +kernel
private theorem w16ProjectionD9Device2_right_6 : pluckerChunk 166 48 48 20 214 28 24 cML_w16ProjectionD9Device2_right rIL_w16ProjectionD9Device2_right 609 26 80 4799298 295760919 = (4806758, 296887564) := by decide +kernel
private theorem w16ProjectionD9Device2_right_7 : pluckerChunk 166 48 48 20 214 28 24 cML_w16ProjectionD9Device2_right rIL_w16ProjectionD9Device2_right 609 26 54 4806758 296887564 = (4806758, 296887564) := by decide +kernel
private theorem w16ProjectionD9Device2_right_8 : pluckerChunk 166 48 48 20 214 28 24 cML_w16ProjectionD9Device2_right rIL_w16ProjectionD9Device2_right 609 26 28 4806758 296887564 = (4806758, 296887564) := by decide +kernel
private theorem w16ProjectionD9Device2_right_9 : pluckerChunk 166 48 48 20 214 28 24 cML_w16ProjectionD9Device2_right rIL_w16ProjectionD9Device2_right 609 26 2 4806758 296887564 = (4806758, 296887564) := by decide +kernel
private theorem w16ProjectionD9Device2_right_10 : pluckerChunk 166 48 48 20 214 28 24 cML_w16ProjectionD9Device2_right rIL_w16ProjectionD9Device2_right 609 2 0 4806758 296887564 = (4806758, 296887564) := by decide +kernel
private theorem w16ProjectionD9Device2_right : pluckerUGFast 166 48 48 20 214 28 = (4806758, 296887564) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device2_right root_w16ProjectionD9Device2_right cm_w16ProjectionD9Device2_right rl_w16ProjectionD9Device2_right
  rw [show 48 + 214 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device2_right_0]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device2_right_1]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device2_right_2]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device2_right_3]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device2_right_4]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device2_right_5]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device2_right_6]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device2_right_7]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device2_right_8]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device2_right_9]
  exact w16ProjectionD9Device2_right_10
private def cML_w16ProjectionD9Device2_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 419, 438, 456, 473, 489, 504, 518, 531, 543, 554, 564, 573, 581, 588, 594, 599, 603, 606, 608]
private def rIL_w16ProjectionD9Device2_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595]
private theorem cMF_w16ProjectionD9Device2_left : cFastB 48 48 20 214 48 48 = 609 := by decide +kernel
private theorem root_w16ProjectionD9Device2_left : Nat.sqrt 609 = 24 := by decide +kernel
private theorem cm_w16ProjectionD9Device2_left : buildCMid 48 48 20 214 (nmin (166 + 1) 48) 0 = cML_w16ProjectionD9Device2_left := by decide +kernel
private theorem rl_w16ProjectionD9Device2_left : buildRInf 20 609 200 1 = rIL_w16ProjectionD9Device2_left := by decide +kernel
private theorem w16ProjectionD9Device2_left_0 : pluckerChunk 166 48 48 20 214 20 24 cML_w16ProjectionD9Device2_left rIL_w16ProjectionD9Device2_left 609 26 236 0 0 = (233191, 5324815) := by decide +kernel
private theorem w16ProjectionD9Device2_left_1 : pluckerChunk 166 48 48 20 214 20 24 cML_w16ProjectionD9Device2_left rIL_w16ProjectionD9Device2_left 609 26 210 233191 5324815 = (1536491, 38971082) := by decide +kernel
private theorem w16ProjectionD9Device2_left_2 : pluckerChunk 166 48 48 20 214 20 24 cML_w16ProjectionD9Device2_left rIL_w16ProjectionD9Device2_left 609 26 184 1536491 38971082 = (3122340, 106491063) := by decide +kernel
private theorem w16ProjectionD9Device2_left_3 : pluckerChunk 166 48 48 20 214 20 24 cML_w16ProjectionD9Device2_left rIL_w16ProjectionD9Device2_left 609 26 158 3122340 106491063 = (4296513, 186900301) := by decide +kernel
private theorem w16ProjectionD9Device2_left_4 : pluckerChunk 166 48 48 20 214 20 24 cML_w16ProjectionD9Device2_left rIL_w16ProjectionD9Device2_left 609 26 132 4296513 186900301 = (5059002, 258791939) := by decide +kernel
private theorem w16ProjectionD9Device2_left_5 : pluckerChunk 166 48 48 20 214 20 24 cML_w16ProjectionD9Device2_left rIL_w16ProjectionD9Device2_left 609 26 106 5059002 258791939 = (5410432, 300833518) := by decide +kernel
private theorem w16ProjectionD9Device2_left_6 : pluckerChunk 166 48 48 20 214 20 24 cML_w16ProjectionD9Device2_left rIL_w16ProjectionD9Device2_left 609 26 80 5410432 300833518 = (5449812, 306454901) := by decide +kernel
private theorem w16ProjectionD9Device2_left_7 : pluckerChunk 166 48 48 20 214 20 24 cML_w16ProjectionD9Device2_left rIL_w16ProjectionD9Device2_left 609 26 54 5449812 306454901 = (5449812, 306454901) := by decide +kernel
private theorem w16ProjectionD9Device2_left_8 : pluckerChunk 166 48 48 20 214 20 24 cML_w16ProjectionD9Device2_left rIL_w16ProjectionD9Device2_left 609 26 28 5449812 306454901 = (5449812, 306454901) := by decide +kernel
private theorem w16ProjectionD9Device2_left_9 : pluckerChunk 166 48 48 20 214 20 24 cML_w16ProjectionD9Device2_left rIL_w16ProjectionD9Device2_left 609 26 2 5449812 306454901 = (5449812, 306454901) := by decide +kernel
private theorem w16ProjectionD9Device2_left_10 : pluckerChunk 166 48 48 20 214 20 24 cML_w16ProjectionD9Device2_left rIL_w16ProjectionD9Device2_left 609 2 0 5449812 306454901 = (5449812, 306454901) := by decide +kernel
private theorem w16ProjectionD9Device2_left : pluckerUGFast 166 48 48 20 214 20 = (5449812, 306454901) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device2_left root_w16ProjectionD9Device2_left cm_w16ProjectionD9Device2_left rl_w16ProjectionD9Device2_left
  rw [show 48 + 214 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device2_left_0]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device2_left_1]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device2_left_2]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device2_left_3]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device2_left_4]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device2_left_5]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device2_left_6]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device2_left_7]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device2_left_8]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device2_left_9]
  exact w16ProjectionD9Device2_left_10
theorem w16ProjectionD9Device2_ok : proved 2601 2750 w16ProjectionD9Device2 := by
  change skewCheck 2601 2750 25000000 20 ⟨121,166,48,48,20,28,306⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device2_count w16ProjectionD9Device2_rank w16ProjectionD9Device2_left w16ProjectionD9Device2_right (by decide +kernel)

def w16ProjectionD9Device3 : Device := ⟨⟨107,147,41,41,17,24,397⟩, 25000000, 17⟩
private theorem w16ProjectionD9Device3_count : triStatsFast 147 41 41 17 = (57375, 4787400, 1504815) := by decide +kernel
private theorem w16ProjectionD9Device3_rank_0 : triRankChunk 107 41 41 17 70 78 0 = 281834 := by decide +kernel
private theorem w16ProjectionD9Device3_rank_1 : triRankChunk 107 41 41 17 70 8 281834 = 1795044 := by decide +kernel
private theorem w16ProjectionD9Device3_rank_2 : triRankChunk 107 41 41 17 8 0 1795044 = 1807254 := by decide +kernel
private theorem w16ProjectionD9Device3_rank : triRankFastB 107 147 41 41 17 = 1807254 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 70 + 78 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device3_rank_0]
  rw [show 78 = 70 + 8 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device3_rank_1]
  exact w16ProjectionD9Device3_rank_2
private def cML_w16ProjectionD9Device3_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_w16ProjectionD9Device3_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432]
private theorem cMF_w16ProjectionD9Device3_right : cFastB 41 41 17 188 41 41 = 450 := by decide +kernel
private theorem root_w16ProjectionD9Device3_right : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_w16ProjectionD9Device3_right : buildCMid 41 41 17 188 (nmin (147 + 1) 41) 0 = cML_w16ProjectionD9Device3_right := by decide +kernel
private theorem rl_w16ProjectionD9Device3_right : buildRInf 24 450 200 1 = rIL_w16ProjectionD9Device3_right := by decide +kernel
private theorem w16ProjectionD9Device3_right_0 : pluckerChunk 147 41 41 17 188 24 21 cML_w16ProjectionD9Device3_right rIL_w16ProjectionD9Device3_right 450 26 203 0 0 = (193424, 5191276) := by decide +kernel
private theorem w16ProjectionD9Device3_right_1 : pluckerChunk 147 41 41 17 188 24 21 cML_w16ProjectionD9Device3_right rIL_w16ProjectionD9Device3_right 450 26 177 193424 5191276 = (1128244, 34813750) := by decide +kernel
private theorem w16ProjectionD9Device3_right_2 : pluckerChunk 147 41 41 17 188 24 21 cML_w16ProjectionD9Device3_right rIL_w16ProjectionD9Device3_right 450 26 151 1128244 34813750 = (1997866, 80660551) := by decide +kernel
private theorem w16ProjectionD9Device3_right_3 : pluckerChunk 147 41 41 17 188 24 21 cML_w16ProjectionD9Device3_right rIL_w16ProjectionD9Device3_right 450 26 125 1997866 80660551 = (2563288, 125032996) := by decide +kernel
private theorem w16ProjectionD9Device3_right_4 : pluckerChunk 147 41 41 17 188 24 21 cML_w16ProjectionD9Device3_right rIL_w16ProjectionD9Device3_right 450 26 99 2563288 125032996 = (2824660, 152128282) := by decide +kernel
private theorem w16ProjectionD9Device3_right_5 : pluckerChunk 147 41 41 17 188 24 21 cML_w16ProjectionD9Device3_right rIL_w16ProjectionD9Device3_right 450 26 73 2824660 152128282 = (2851570, 155519559) := by decide +kernel
private theorem w16ProjectionD9Device3_right_6 : pluckerChunk 147 41 41 17 188 24 21 cML_w16ProjectionD9Device3_right rIL_w16ProjectionD9Device3_right 450 26 47 2851570 155519559 = (2851570, 155519559) := by decide +kernel
private theorem w16ProjectionD9Device3_right_7 : pluckerChunk 147 41 41 17 188 24 21 cML_w16ProjectionD9Device3_right rIL_w16ProjectionD9Device3_right 450 26 21 2851570 155519559 = (2851570, 155519559) := by decide +kernel
private theorem w16ProjectionD9Device3_right_8 : pluckerChunk 147 41 41 17 188 24 21 cML_w16ProjectionD9Device3_right rIL_w16ProjectionD9Device3_right 450 21 0 2851570 155519559 = (2851570, 155519559) := by decide +kernel
private theorem w16ProjectionD9Device3_right : pluckerUGFast 147 41 41 17 188 24 = (2851570, 155519559) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device3_right root_w16ProjectionD9Device3_right cm_w16ProjectionD9Device3_right rl_w16ProjectionD9Device3_right
  rw [show 41 + 188 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device3_right_0]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device3_right_1]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device3_right_2]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device3_right_3]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device3_right_4]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device3_right_5]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device3_right_6]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device3_right_7]
  exact w16ProjectionD9Device3_right_8
private def cML_w16ProjectionD9Device3_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_w16ProjectionD9Device3_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441]
private theorem cMF_w16ProjectionD9Device3_left : cFastB 41 41 17 188 41 41 = 450 := by decide +kernel
private theorem root_w16ProjectionD9Device3_left : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_w16ProjectionD9Device3_left : buildCMid 41 41 17 188 (nmin (147 + 1) 41) 0 = cML_w16ProjectionD9Device3_left := by decide +kernel
private theorem rl_w16ProjectionD9Device3_left : buildRInf 17 450 200 1 = rIL_w16ProjectionD9Device3_left := by decide +kernel
private theorem w16ProjectionD9Device3_left_0 : pluckerChunk 147 41 41 17 188 17 21 cML_w16ProjectionD9Device3_left rIL_w16ProjectionD9Device3_left 450 26 203 0 0 = (205527, 4077114) := by decide +kernel
private theorem w16ProjectionD9Device3_left_1 : pluckerChunk 147 41 41 17 188 17 21 cML_w16ProjectionD9Device3_left rIL_w16ProjectionD9Device3_left 450 26 177 205527 4077114 = (1208062, 28769327) := by decide +kernel
private theorem w16ProjectionD9Device3_left_2 : pluckerChunk 147 41 41 17 188 17 21 cML_w16ProjectionD9Device3_left rIL_w16ProjectionD9Device3_left 450 26 151 1208062 28769327 = (2161274, 72239286) := by decide +kernel
private theorem w16ProjectionD9Device3_left_3 : pluckerChunk 147 41 41 17 188 17 21 cML_w16ProjectionD9Device3_left rIL_w16ProjectionD9Device3_left 450 26 125 2161274 72239286 = (2810286, 118581569) := by decide +kernel
private theorem w16ProjectionD9Device3_left_4 : pluckerChunk 147 41 41 17 188 17 21 cML_w16ProjectionD9Device3_left rIL_w16ProjectionD9Device3_left 450 26 99 2810286 118581569 = (3155098, 151977755) := by decide +kernel
private theorem w16ProjectionD9Device3_left_5 : pluckerChunk 147 41 41 17 188 17 21 cML_w16ProjectionD9Device3_left rIL_w16ProjectionD9Device3_left 450 26 73 3155098 151977755 = (3224061, 160246063) := by decide +kernel
private theorem w16ProjectionD9Device3_left_6 : pluckerChunk 147 41 41 17 188 17 21 cML_w16ProjectionD9Device3_left rIL_w16ProjectionD9Device3_left 450 26 47 3224061 160246063 = (3224061, 160246063) := by decide +kernel
private theorem w16ProjectionD9Device3_left_7 : pluckerChunk 147 41 41 17 188 17 21 cML_w16ProjectionD9Device3_left rIL_w16ProjectionD9Device3_left 450 26 21 3224061 160246063 = (3224061, 160246063) := by decide +kernel
private theorem w16ProjectionD9Device3_left_8 : pluckerChunk 147 41 41 17 188 17 21 cML_w16ProjectionD9Device3_left rIL_w16ProjectionD9Device3_left 450 21 0 3224061 160246063 = (3224061, 160246063) := by decide +kernel
private theorem w16ProjectionD9Device3_left : pluckerUGFast 147 41 41 17 188 17 = (3224061, 160246063) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device3_left root_w16ProjectionD9Device3_left cm_w16ProjectionD9Device3_left rl_w16ProjectionD9Device3_left
  rw [show 41 + 188 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device3_left_0]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device3_left_1]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device3_left_2]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device3_left_3]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device3_left_4]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device3_left_5]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device3_left_6]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device3_left_7]
  exact w16ProjectionD9Device3_left_8
theorem w16ProjectionD9Device3_ok : proved 2601 2750 w16ProjectionD9Device3 := by
  change skewCheck 2601 2750 25000000 17 ⟨107,147,41,41,17,24,397⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device3_count w16ProjectionD9Device3_rank w16ProjectionD9Device3_left w16ProjectionD9Device3_right (by decide +kernel)

def w16ProjectionD9Device4 : Device := ⟨⟨112,153,46,46,17,12,129⟩, 8500000, 17⟩
private theorem w16ProjectionD9Device4_count : triStatsFast 153 46 46 17 = (70740, 6197625, 2046381) := by decide +kernel
private theorem w16ProjectionD9Device4_rank_0 : triRankChunk 112 46 46 17 70 84 0 = 347574 := by decide +kernel
private theorem w16ProjectionD9Device4_rank_1 : triRankChunk 112 46 46 17 70 14 347574 = 2263243 := by decide +kernel
private theorem w16ProjectionD9Device4_rank_2 : triRankChunk 112 46 46 17 14 0 2263243 = 2320503 := by decide +kernel
private theorem w16ProjectionD9Device4_rank : triRankFastB 112 153 46 46 17 = 2320503 := by
  apply triRankFastB_of_chunk
  rw [show 153 + 1 = 70 + 84 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device4_rank_0]
  rw [show 84 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device4_rank_1]
  exact w16ProjectionD9Device4_rank_2
private def cML_w16ProjectionD9Device4_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537, 539]
private def rIL_w16ProjectionD9Device4_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522]
private theorem cMF_w16ProjectionD9Device4_right : cFastB 46 46 17 199 46 46 = 540 := by decide +kernel
private theorem root_w16ProjectionD9Device4_right : Nat.sqrt 540 = 23 := by decide +kernel
private theorem cm_w16ProjectionD9Device4_right : buildCMid 46 46 17 199 (nmin (153 + 1) 46) 0 = cML_w16ProjectionD9Device4_right := by decide +kernel
private theorem rl_w16ProjectionD9Device4_right : buildRInf 12 540 200 1 = rIL_w16ProjectionD9Device4_right := by decide +kernel
private theorem w16ProjectionD9Device4_right_0 : pluckerChunk 153 46 46 17 199 12 23 cML_w16ProjectionD9Device4_right rIL_w16ProjectionD9Device4_right 540 26 219 0 0 = (224546, 3331222) := by decide +kernel
private theorem w16ProjectionD9Device4_right_1 : pluckerChunk 153 46 46 17 199 12 23 cML_w16ProjectionD9Device4_right rIL_w16ProjectionD9Device4_right 540 26 193 224546 3331222 = (1418992, 25180331) := by decide +kernel
private theorem w16ProjectionD9Device4_right_2 : pluckerChunk 153 46 46 17 199 12 23 cML_w16ProjectionD9Device4_right rIL_w16ProjectionD9Device4_right 540 26 167 1418992 25180331 = (2754145, 72673211) := by decide +kernel
private theorem w16ProjectionD9Device4_right_3 : pluckerChunk 153 46 46 17 199 12 23 cML_w16ProjectionD9Device4_right rIL_w16ProjectionD9Device4_right 540 26 141 2754145 72673211 = (3725089, 132252575) := by decide +kernel
private theorem w16ProjectionD9Device4_right_4 : pluckerChunk 153 46 46 17 199 12 23 cML_w16ProjectionD9Device4_right rIL_w16ProjectionD9Device4_right 540 26 115 3725089 132252575 = (4330993, 185009747) := by decide +kernel
private theorem w16ProjectionD9Device4_right_5 : pluckerChunk 153 46 46 17 199 12 23 cML_w16ProjectionD9Device4_right rIL_w16ProjectionD9Device4_right 540 26 89 4330993 185009747 = (4575020, 212337388) := by decide +kernel
private theorem w16ProjectionD9Device4_right_6 : pluckerChunk 153 46 46 17 199 12 23 cML_w16ProjectionD9Device4_right rIL_w16ProjectionD9Device4_right 540 26 63 4575020 212337388 = (4591516, 214559210) := by decide +kernel
private theorem w16ProjectionD9Device4_right_7 : pluckerChunk 153 46 46 17 199 12 23 cML_w16ProjectionD9Device4_right rIL_w16ProjectionD9Device4_right 540 26 37 4591516 214559210 = (4591516, 214559210) := by decide +kernel
private theorem w16ProjectionD9Device4_right_8 : pluckerChunk 153 46 46 17 199 12 23 cML_w16ProjectionD9Device4_right rIL_w16ProjectionD9Device4_right 540 26 11 4591516 214559210 = (4591516, 214559210) := by decide +kernel
private theorem w16ProjectionD9Device4_right_9 : pluckerChunk 153 46 46 17 199 12 23 cML_w16ProjectionD9Device4_right rIL_w16ProjectionD9Device4_right 540 11 0 4591516 214559210 = (4591516, 214559210) := by decide +kernel
private theorem w16ProjectionD9Device4_right : pluckerUGFast 153 46 46 17 199 12 = (4591516, 214559210) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device4_right root_w16ProjectionD9Device4_right cm_w16ProjectionD9Device4_right rl_w16ProjectionD9Device4_right
  rw [show 46 + 199 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device4_right_0]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device4_right_1]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device4_right_2]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device4_right_3]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device4_right_4]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device4_right_5]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device4_right_6]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device4_right_7]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device4_right_8]
  exact w16ProjectionD9Device4_right_9
private def cML_w16ProjectionD9Device4_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537, 539]
private def rIL_w16ProjectionD9Device4_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem cMF_w16ProjectionD9Device4_left : cFastB 46 46 17 199 46 46 = 540 := by decide +kernel
private theorem root_w16ProjectionD9Device4_left : Nat.sqrt 540 = 23 := by decide +kernel
private theorem cm_w16ProjectionD9Device4_left : buildCMid 46 46 17 199 (nmin (153 + 1) 46) 0 = cML_w16ProjectionD9Device4_left := by decide +kernel
private theorem rl_w16ProjectionD9Device4_left : buildRInf 17 540 200 1 = rIL_w16ProjectionD9Device4_left := by decide +kernel
private theorem w16ProjectionD9Device4_left_0 : pluckerChunk 153 46 46 17 199 17 23 cML_w16ProjectionD9Device4_left rIL_w16ProjectionD9Device4_left 540 26 219 0 0 = (215901, 4282662) := by decide +kernel
private theorem w16ProjectionD9Device4_left_1 : pluckerChunk 153 46 46 17 199 17 23 cML_w16ProjectionD9Device4_left rIL_w16ProjectionD9Device4_left 540 26 193 215901 4282662 = (1357930, 30979326) := by decide +kernel
private theorem w16ProjectionD9Device4_left_2 : pluckerChunk 153 46 46 17 199 17 23 cML_w16ProjectionD9Device4_left rIL_w16ProjectionD9Device4_left 540 26 167 1357930 30979326 = (2610085, 82951309) := by decide +kernel
private theorem w16ProjectionD9Device4_left_3 : pluckerChunk 153 46 46 17 199 17 23 cML_w16ProjectionD9Device4_left rIL_w16ProjectionD9Device4_left 540 26 141 2610085 82951309 = (3497231, 142723203) := by decide +kernel
private theorem w16ProjectionD9Device4_left_4 : pluckerChunk 153 46 46 17 199 17 23 cML_w16ProjectionD9Device4_left rIL_w16ProjectionD9Device4_left 540 26 115 3497231 142723203 = (4019337, 191315409) := by decide +kernel
private theorem w16ProjectionD9Device4_left_5 : pluckerChunk 153 46 46 17 199 17 23 cML_w16ProjectionD9Device4_left rIL_w16ProjectionD9Device4_left 540 26 89 4019337 191315409 = (4186402, 210971566) := by decide +kernel
private theorem w16ProjectionD9Device4_left_6 : pluckerChunk 153 46 46 17 199 17 23 cML_w16ProjectionD9Device4_left rIL_w16ProjectionD9Device4_left 540 26 63 4186402 210971566 = (4189212, 211369626) := by decide +kernel
private theorem w16ProjectionD9Device4_left_7 : pluckerChunk 153 46 46 17 199 17 23 cML_w16ProjectionD9Device4_left rIL_w16ProjectionD9Device4_left 540 26 37 4189212 211369626 = (4189212, 211369626) := by decide +kernel
private theorem w16ProjectionD9Device4_left_8 : pluckerChunk 153 46 46 17 199 17 23 cML_w16ProjectionD9Device4_left rIL_w16ProjectionD9Device4_left 540 26 11 4189212 211369626 = (4189212, 211369626) := by decide +kernel
private theorem w16ProjectionD9Device4_left_9 : pluckerChunk 153 46 46 17 199 17 23 cML_w16ProjectionD9Device4_left rIL_w16ProjectionD9Device4_left 540 11 0 4189212 211369626 = (4189212, 211369626) := by decide +kernel
private theorem w16ProjectionD9Device4_left : pluckerUGFast 153 46 46 17 199 17 = (4189212, 211369626) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device4_left root_w16ProjectionD9Device4_left cm_w16ProjectionD9Device4_left rl_w16ProjectionD9Device4_left
  rw [show 46 + 199 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device4_left_0]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device4_left_1]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device4_left_2]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device4_left_3]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device4_left_4]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device4_left_5]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device4_left_6]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device4_left_7]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device4_left_8]
  exact w16ProjectionD9Device4_left_9
theorem w16ProjectionD9Device4_ok : proved 2601 2750 w16ProjectionD9Device4 := by
  change skewCheck 2601 2750 8500000 17 ⟨112,153,46,46,17,12,129⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device4_count w16ProjectionD9Device4_rank w16ProjectionD9Device4_left w16ProjectionD9Device4_right (by decide +kernel)

def w16ProjectionD9Device5 : Device := ⟨⟨104,142,42,42,15,12,141⟩, 8500000, 15⟩
private theorem w16ProjectionD9Device5_count : triStatsFast 142 42 42 15 = (54656, 4435088, 1435984) := by decide +kernel
private theorem w16ProjectionD9Device5_rank_0 : triRankChunk 104 42 42 15 70 73 0 = 312977 := by decide +kernel
private theorem w16ProjectionD9Device5_rank_1 : triRankChunk 104 42 42 15 70 3 312977 = 1671173 := by decide +kernel
private theorem w16ProjectionD9Device5_rank_2 : triRankChunk 104 42 42 15 3 0 1671173 = 1672198 := by decide +kernel
private theorem w16ProjectionD9Device5_rank : triRankFastB 104 142 42 42 15 = 1672198 := by
  apply triRankFastB_of_chunk
  rw [show 142 + 1 = 70 + 73 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device5_rank_0]
  rw [show 73 = 70 + 3 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device5_rank_1]
  exact w16ProjectionD9Device5_rank_2
private def cML_w16ProjectionD9Device5_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 343, 357, 370, 382, 393, 403, 412, 420, 427, 433, 438, 442, 445, 447]
private def rIL_w16ProjectionD9Device5_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442]
private theorem cMF_w16ProjectionD9Device5_right : cFastB 42 42 15 184 42 42 = 448 := by decide +kernel
private theorem root_w16ProjectionD9Device5_right : Nat.sqrt 448 = 21 := by decide +kernel
private theorem cm_w16ProjectionD9Device5_right : buildCMid 42 42 15 184 (nmin (142 + 1) 42) 0 = cML_w16ProjectionD9Device5_right := by decide +kernel
private theorem rl_w16ProjectionD9Device5_right : buildRInf 12 448 200 1 = rIL_w16ProjectionD9Device5_right := by decide +kernel
private theorem w16ProjectionD9Device5_right_0 : pluckerChunk 142 42 42 15 184 12 21 cML_w16ProjectionD9Device5_right rIL_w16ProjectionD9Device5_right 448 26 200 0 0 = (205527, 3049479) := by decide +kernel
private theorem w16ProjectionD9Device5_right_1 : pluckerChunk 142 42 42 15 184 12 21 cML_w16ProjectionD9Device5_right rIL_w16ProjectionD9Device5_right 448 26 174 205527 3049479 = (1196971, 22275930) := by decide +kernel
private theorem w16ProjectionD9Device5_right_2 : pluckerChunk 142 42 42 15 184 12 21 cML_w16ProjectionD9Device5_right rIL_w16ProjectionD9Device5_right 448 26 148 1196971 22275930 = (2153714, 60010312) := by decide +kernel
private theorem w16ProjectionD9Device5_right_3 : pluckerChunk 142 42 42 15 184 12 21 cML_w16ProjectionD9Device5_right rIL_w16ProjectionD9Device5_right 448 26 122 2153714 60010312 = (2807640, 102673114) := by decide +kernel
private theorem w16ProjectionD9Device5_right_4 : pluckerChunk 142 42 42 15 184 12 21 cML_w16ProjectionD9Device5_right rIL_w16ProjectionD9Device5_right 448 26 96 2807640 102673114 = (3158718, 134518543) := by decide +kernel
private theorem w16ProjectionD9Device5_right_5 : pluckerChunk 142 42 42 15 184 12 21 cML_w16ProjectionD9Device5_right rIL_w16ProjectionD9Device5_right 448 26 70 3158718 134518543 = (3234144, 143120779) := by decide +kernel
private theorem w16ProjectionD9Device5_right_6 : pluckerChunk 142 42 42 15 184 12 21 cML_w16ProjectionD9Device5_right rIL_w16ProjectionD9Device5_right 448 26 44 3234144 143120779 = (3234150, 143121624) := by decide +kernel
private theorem w16ProjectionD9Device5_right_7 : pluckerChunk 142 42 42 15 184 12 21 cML_w16ProjectionD9Device5_right rIL_w16ProjectionD9Device5_right 448 26 18 3234150 143121624 = (3234150, 143121624) := by decide +kernel
private theorem w16ProjectionD9Device5_right_8 : pluckerChunk 142 42 42 15 184 12 21 cML_w16ProjectionD9Device5_right rIL_w16ProjectionD9Device5_right 448 18 0 3234150 143121624 = (3234150, 143121624) := by decide +kernel
private theorem w16ProjectionD9Device5_right : pluckerUGFast 142 42 42 15 184 12 = (3234150, 143121624) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device5_right root_w16ProjectionD9Device5_right cm_w16ProjectionD9Device5_right rl_w16ProjectionD9Device5_right
  rw [show 42 + 184 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device5_right_0]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device5_right_1]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device5_right_2]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device5_right_3]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device5_right_4]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device5_right_5]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device5_right_6]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device5_right_7]
  exact w16ProjectionD9Device5_right_8
private def cML_w16ProjectionD9Device5_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 343, 357, 370, 382, 393, 403, 412, 420, 427, 433, 438, 442, 445, 447]
private def rIL_w16ProjectionD9Device5_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424]
private theorem cMF_w16ProjectionD9Device5_left : cFastB 42 42 15 184 42 42 = 448 := by decide +kernel
private theorem root_w16ProjectionD9Device5_left : Nat.sqrt 448 = 21 := by decide +kernel
private theorem cm_w16ProjectionD9Device5_left : buildCMid 42 42 15 184 (nmin (142 + 1) 42) 0 = cML_w16ProjectionD9Device5_left := by decide +kernel
private theorem rl_w16ProjectionD9Device5_left : buildRInf 15 448 200 1 = rIL_w16ProjectionD9Device5_left := by decide +kernel
private theorem w16ProjectionD9Device5_left_0 : pluckerChunk 142 42 42 15 184 15 21 cML_w16ProjectionD9Device5_left rIL_w16ProjectionD9Device5_left 448 26 200 0 0 = (200340, 3573660) := by decide +kernel
private theorem w16ProjectionD9Device5_left_1 : pluckerChunk 142 42 42 15 184 15 21 cML_w16ProjectionD9Device5_left rIL_w16ProjectionD9Device5_left 448 26 174 200340 3573660 = (1162161, 25225023) := by decide +kernel
private theorem w16ProjectionD9Device5_left_2 : pluckerChunk 142 42 42 15 184 15 21 cML_w16ProjectionD9Device5_left rIL_w16ProjectionD9Device5_left 448 26 148 1162161 25225023 = (2077829, 64584551) := by decide +kernel
private theorem w16ProjectionD9Device5_left_3 : pluckerChunk 142 42 42 15 184 15 21 cML_w16ProjectionD9Device5_left rIL_w16ProjectionD9Device5_left 448 26 122 2077829 64584551 = (2690649, 106737311) := by decide +kernel
private theorem w16ProjectionD9Device5_left_4 : pluckerChunk 142 42 42 15 184 15 21 cML_w16ProjectionD9Device5_left rIL_w16ProjectionD9Device5_left 448 26 96 2690649 106737311 = (3000626, 135935460) := by decide +kernel
private theorem w16ProjectionD9Device5_left_5 : pluckerChunk 142 42 42 15 184 15 21 cML_w16ProjectionD9Device5_left rIL_w16ProjectionD9Device5_left 448 26 70 3000626 135935460 = (3050445, 141768969) := by decide +kernel
private theorem w16ProjectionD9Device5_left_6 : pluckerChunk 142 42 42 15 184 15 21 cML_w16ProjectionD9Device5_left rIL_w16ProjectionD9Device5_left 448 26 44 3050445 141768969 = (3050445, 141768969) := by decide +kernel
private theorem w16ProjectionD9Device5_left_7 : pluckerChunk 142 42 42 15 184 15 21 cML_w16ProjectionD9Device5_left rIL_w16ProjectionD9Device5_left 448 26 18 3050445 141768969 = (3050445, 141768969) := by decide +kernel
private theorem w16ProjectionD9Device5_left_8 : pluckerChunk 142 42 42 15 184 15 21 cML_w16ProjectionD9Device5_left rIL_w16ProjectionD9Device5_left 448 18 0 3050445 141768969 = (3050445, 141768969) := by decide +kernel
private theorem w16ProjectionD9Device5_left : pluckerUGFast 142 42 42 15 184 15 = (3050445, 141768969) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device5_left root_w16ProjectionD9Device5_left cm_w16ProjectionD9Device5_left rl_w16ProjectionD9Device5_left
  rw [show 42 + 184 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device5_left_0]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device5_left_1]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device5_left_2]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device5_left_3]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device5_left_4]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device5_left_5]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device5_left_6]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device5_left_7]
  exact w16ProjectionD9Device5_left_8
theorem w16ProjectionD9Device5_ok : proved 2601 2750 w16ProjectionD9Device5 := by
  change skewCheck 2601 2750 8500000 15 ⟨104,142,42,42,15,12,141⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device5_count w16ProjectionD9Device5_rank w16ProjectionD9Device5_left w16ProjectionD9Device5_right (by decide +kernel)

def w16ProjectionD9Device6 : Device := ⟨⟨92,126,37,37,13,8,123⟩, 8500000, 13⟩
private theorem w16ProjectionD9Device6_count : triStatsFast 126 37 37 13 = (37975, 2731750, 876120) := by decide +kernel
private theorem w16ProjectionD9Device6_rank_0 : triRankChunk 92 37 37 13 70 57 0 = 276460 := by decide +kernel
private theorem w16ProjectionD9Device6_rank_1 : triRankChunk 92 37 37 13 57 0 276460 = 1026161 := by decide +kernel
private theorem w16ProjectionD9Device6_rank : triRankFastB 92 126 37 37 13 = 1026161 := by
  apply triRankFastB_of_chunk
  rw [show 126 + 1 = 70 + 57 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device6_rank_0]
  exact w16ProjectionD9Device6_rank_1
private def cML_w16ProjectionD9Device6_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 272, 284, 295, 305, 314, 322, 329, 335, 340, 344, 347, 349]
private def rIL_w16ProjectionD9Device6_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333]
private theorem cMF_w16ProjectionD9Device6_right : cFastB 37 37 13 163 37 37 = 350 := by decide +kernel
private theorem root_w16ProjectionD9Device6_right : Nat.sqrt 350 = 18 := by decide +kernel
private theorem cm_w16ProjectionD9Device6_right : buildCMid 37 37 13 163 (nmin (126 + 1) 37) 0 = cML_w16ProjectionD9Device6_right := by decide +kernel
private theorem rl_w16ProjectionD9Device6_right : buildRInf 8 350 200 1 = rIL_w16ProjectionD9Device6_right := by decide +kernel
private theorem w16ProjectionD9Device6_right_0 : pluckerChunk 126 37 37 13 163 8 18 cML_w16ProjectionD9Device6_right rIL_w16ProjectionD9Device6_right 350 26 174 0 0 = (184779, 2003007) := by decide +kernel
private theorem w16ProjectionD9Device6_right_1 : pluckerChunk 126 37 37 13 163 8 18 cML_w16ProjectionD9Device6_right rIL_w16ProjectionD9Device6_right 350 26 148 184779 2003007 = (940651, 14790591) := by decide +kernel
private theorem w16ProjectionD9Device6_right_2 : pluckerChunk 126 37 37 13 163 8 18 cML_w16ProjectionD9Device6_right rIL_w16ProjectionD9Device6_right 350 26 122 940651 14790591 = (1568394, 39209503) := by decide +kernel
private theorem w16ProjectionD9Device6_right_3 : pluckerChunk 126 37 37 13 163 8 18 cML_w16ProjectionD9Device6_right rIL_w16ProjectionD9Device6_right 350 26 96 1568394 39209503 = (1959538, 64448340) := by decide +kernel
private theorem w16ProjectionD9Device6_right_4 : pluckerChunk 126 37 37 13 163 8 18 cML_w16ProjectionD9Device6_right rIL_w16ProjectionD9Device6_right 350 26 70 1959538 64448340 = (2115373, 78330952) := by decide +kernel
private theorem w16ProjectionD9Device6_right_5 : pluckerChunk 126 37 37 13 163 8 18 cML_w16ProjectionD9Device6_right rIL_w16ProjectionD9Device6_right 350 26 44 2115373 78330952 = (2123983, 79284517) := by decide +kernel
private theorem w16ProjectionD9Device6_right_6 : pluckerChunk 126 37 37 13 163 8 18 cML_w16ProjectionD9Device6_right rIL_w16ProjectionD9Device6_right 350 26 18 2123983 79284517 = (2123983, 79284517) := by decide +kernel
private theorem w16ProjectionD9Device6_right_7 : pluckerChunk 126 37 37 13 163 8 18 cML_w16ProjectionD9Device6_right rIL_w16ProjectionD9Device6_right 350 18 0 2123983 79284517 = (2123983, 79284517) := by decide +kernel
private theorem w16ProjectionD9Device6_right : pluckerUGFast 126 37 37 13 163 8 = (2123983, 79284517) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device6_right root_w16ProjectionD9Device6_right cm_w16ProjectionD9Device6_right rl_w16ProjectionD9Device6_right
  rw [show 37 + 163 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device6_right_0]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device6_right_1]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device6_right_2]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device6_right_3]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device6_right_4]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device6_right_5]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device6_right_6]
  exact w16ProjectionD9Device6_right_7
private def cML_w16ProjectionD9Device6_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 272, 284, 295, 305, 314, 322, 329, 335, 340, 344, 347, 349]
private def rIL_w16ProjectionD9Device6_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327]
private theorem cMF_w16ProjectionD9Device6_left : cFastB 37 37 13 163 37 37 = 350 := by decide +kernel
private theorem root_w16ProjectionD9Device6_left : Nat.sqrt 350 = 18 := by decide +kernel
private theorem cm_w16ProjectionD9Device6_left : buildCMid 37 37 13 163 (nmin (126 + 1) 37) 0 = cML_w16ProjectionD9Device6_left := by decide +kernel
private theorem rl_w16ProjectionD9Device6_left : buildRInf 13 350 200 1 = rIL_w16ProjectionD9Device6_left := by decide +kernel
private theorem w16ProjectionD9Device6_left_0 : pluckerChunk 126 37 37 13 163 13 18 cML_w16ProjectionD9Device6_left rIL_w16ProjectionD9Device6_left 350 26 174 0 0 = (176134, 2790192) := by decide +kernel
private theorem w16ProjectionD9Device6_left_1 : pluckerChunk 126 37 37 13 163 13 18 cML_w16ProjectionD9Device6_left rIL_w16ProjectionD9Device6_left 350 26 148 176134 2790192 = (886936, 18701168) := by decide +kernel
private theorem w16ProjectionD9Device6_left_2 : pluckerChunk 126 37 37 13 163 13 18 cML_w16ProjectionD9Device6_left rIL_w16ProjectionD9Device6_left 350 26 122 886936 18701168 = (1457532, 44496483) := by decide +kernel
private theorem w16ProjectionD9Device6_left_3 : pluckerChunk 126 37 37 13 163 13 18 cML_w16ProjectionD9Device6_left rIL_w16ProjectionD9Device6_left 350 26 96 1457532 44496483 = (1791528, 68140090) := by decide +kernel
private theorem w16ProjectionD9Device6_left_4 : pluckerChunk 126 37 37 13 163 13 18 cML_w16ProjectionD9Device6_left rIL_w16ProjectionD9Device6_left 350 26 70 1791528 68140090 = (1894139, 77862825) := by decide +kernel
private theorem w16ProjectionD9Device6_left_5 : pluckerChunk 126 37 37 13 163 13 18 cML_w16ProjectionD9Device6_left rIL_w16ProjectionD9Device6_left 350 26 44 1894139 77862825 = (1894960, 77959797) := by decide +kernel
private theorem w16ProjectionD9Device6_left_6 : pluckerChunk 126 37 37 13 163 13 18 cML_w16ProjectionD9Device6_left rIL_w16ProjectionD9Device6_left 350 26 18 1894960 77959797 = (1894960, 77959797) := by decide +kernel
private theorem w16ProjectionD9Device6_left_7 : pluckerChunk 126 37 37 13 163 13 18 cML_w16ProjectionD9Device6_left rIL_w16ProjectionD9Device6_left 350 18 0 1894960 77959797 = (1894960, 77959797) := by decide +kernel
private theorem w16ProjectionD9Device6_left : pluckerUGFast 126 37 37 13 163 13 = (1894960, 77959797) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device6_left root_w16ProjectionD9Device6_left cm_w16ProjectionD9Device6_left rl_w16ProjectionD9Device6_left
  rw [show 37 + 163 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device6_left_0]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device6_left_1]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device6_left_2]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device6_left_3]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device6_left_4]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device6_left_5]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device6_left_6]
  exact w16ProjectionD9Device6_left_7
theorem w16ProjectionD9Device6_ok : proved 2601 2750 w16ProjectionD9Device6 := by
  change skewCheck 2601 2750 8500000 13 ⟨92,126,37,37,13,8,123⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device6_count w16ProjectionD9Device6_rank w16ProjectionD9Device6_left w16ProjectionD9Device6_right (by decide +kernel)

def w16ProjectionD9Device7 : Device := ⟨⟨81,111,32,32,11,6,123⟩, 8500000, 11⟩
private theorem w16ProjectionD9Device7_count : triStatsFast 111 32 32 11 = (25344, 1602458, 503668) := by decide +kernel
private theorem w16ProjectionD9Device7_rank_0 : triRankChunk 81 32 32 11 70 42 0 = 238039 := by decide +kernel
private theorem w16ProjectionD9Device7_rank_1 : triRankChunk 81 32 32 11 42 0 238039 = 605285 := by decide +kernel
private theorem w16ProjectionD9Device7_rank : triRankFastB 81 111 32 32 11 = 605285 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device7_rank_0]
  exact w16ProjectionD9Device7_rank_1
private def cML_w16ProjectionD9Device7_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_w16ProjectionD9Device7_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261]
private theorem cMF_w16ProjectionD9Device7_right : cFastB 32 32 11 143 32 32 = 264 := by decide +kernel
private theorem root_w16ProjectionD9Device7_right : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_w16ProjectionD9Device7_right : buildCMid 32 32 11 143 (nmin (111 + 1) 32) 0 = cML_w16ProjectionD9Device7_right := by decide +kernel
private theorem rl_w16ProjectionD9Device7_right : buildRInf 6 264 200 1 = rIL_w16ProjectionD9Device7_right := by decide +kernel
private theorem w16ProjectionD9Device7_right_0 : pluckerChunk 111 32 32 11 143 6 16 cML_w16ProjectionD9Device7_right rIL_w16ProjectionD9Device7_right 264 26 149 0 0 = (162011, 1434496) := by decide +kernel
private theorem w16ProjectionD9Device7_right_1 : pluckerChunk 111 32 32 11 143 6 16 cML_w16ProjectionD9Device7_right rIL_w16ProjectionD9Device7_right 264 26 123 162011 1434496 = (684197, 10327885) := by decide +kernel
private theorem w16ProjectionD9Device7_right_2 : pluckerChunk 111 32 32 11 143 6 16 cML_w16ProjectionD9Device7_right rIL_w16ProjectionD9Device7_right 264 26 97 684197 10327885 = (1056881, 25546881) := by decide +kernel
private theorem w16ProjectionD9Device7_right_3 : pluckerChunk 111 32 32 11 143 6 16 cML_w16ProjectionD9Device7_right rIL_w16ProjectionD9Device7_right 264 26 71 1056881 25546881 = (1251101, 38372837) := by decide +kernel
private theorem w16ProjectionD9Device7_right_4 : pluckerChunk 111 32 32 11 143 6 16 cML_w16ProjectionD9Device7_right rIL_w16ProjectionD9Device7_right 264 26 45 1251101 38372837 = (1286411, 41482652) := by decide +kernel
private theorem w16ProjectionD9Device7_right_5 : pluckerChunk 111 32 32 11 143 6 16 cML_w16ProjectionD9Device7_right rIL_w16ProjectionD9Device7_right 264 26 19 1286411 41482652 = (1286411, 41482652) := by decide +kernel
private theorem w16ProjectionD9Device7_right_6 : pluckerChunk 111 32 32 11 143 6 16 cML_w16ProjectionD9Device7_right rIL_w16ProjectionD9Device7_right 264 19 0 1286411 41482652 = (1286411, 41482652) := by decide +kernel
private theorem w16ProjectionD9Device7_right : pluckerUGFast 111 32 32 11 143 6 = (1286411, 41482652) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device7_right root_w16ProjectionD9Device7_right cm_w16ProjectionD9Device7_right rl_w16ProjectionD9Device7_right
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device7_right_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device7_right_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device7_right_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device7_right_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device7_right_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device7_right_5]
  exact w16ProjectionD9Device7_right_6
private def cML_w16ProjectionD9Device7_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_w16ProjectionD9Device7_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem cMF_w16ProjectionD9Device7_left : cFastB 32 32 11 143 32 32 = 264 := by decide +kernel
private theorem root_w16ProjectionD9Device7_left : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_w16ProjectionD9Device7_left : buildCMid 32 32 11 143 (nmin (111 + 1) 32) 0 = cML_w16ProjectionD9Device7_left := by decide +kernel
private theorem rl_w16ProjectionD9Device7_left : buildRInf 11 264 200 1 = rIL_w16ProjectionD9Device7_left := by decide +kernel
private theorem w16ProjectionD9Device7_left_0 : pluckerChunk 111 32 32 11 143 11 16 cML_w16ProjectionD9Device7_left rIL_w16ProjectionD9Device7_left 264 26 149 0 0 = (153381, 2125246) := by decide +kernel
private theorem w16ProjectionD9Device7_left_1 : pluckerChunk 111 32 32 11 143 11 16 cML_w16ProjectionD9Device7_left rIL_w16ProjectionD9Device7_left 264 26 123 153381 2125246 = (636729, 13153888) := by decide +kernel
private theorem w16ProjectionD9Device7_left_2 : pluckerChunk 111 32 32 11 143 11 16 cML_w16ProjectionD9Device7_left rIL_w16ProjectionD9Device7_left 264 26 97 636729 13153888 = (964771, 28683402) := by decide +kernel
private theorem w16ProjectionD9Device7_left_3 : pluckerChunk 111 32 32 11 143 11 16 cML_w16ProjectionD9Device7_left rIL_w16ProjectionD9Device7_left 264 26 71 964771 28683402 = (1114365, 39499632) := by decide +kernel
private theorem w16ProjectionD9Device7_left_4 : pluckerChunk 111 32 32 11 143 11 16 cML_w16ProjectionD9Device7_left rIL_w16ProjectionD9Device7_left 264 26 45 1114365 39499632 = (1127483, 40729140) := by decide +kernel
private theorem w16ProjectionD9Device7_left_5 : pluckerChunk 111 32 32 11 143 11 16 cML_w16ProjectionD9Device7_left rIL_w16ProjectionD9Device7_left 264 26 19 1127483 40729140 = (1127483, 40729140) := by decide +kernel
private theorem w16ProjectionD9Device7_left_6 : pluckerChunk 111 32 32 11 143 11 16 cML_w16ProjectionD9Device7_left rIL_w16ProjectionD9Device7_left 264 19 0 1127483 40729140 = (1127483, 40729140) := by decide +kernel
private theorem w16ProjectionD9Device7_left : pluckerUGFast 111 32 32 11 143 11 = (1127483, 40729140) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device7_left root_w16ProjectionD9Device7_left cm_w16ProjectionD9Device7_left rl_w16ProjectionD9Device7_left
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device7_left_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device7_left_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device7_left_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device7_left_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device7_left_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device7_left_5]
  exact w16ProjectionD9Device7_left_6
theorem w16ProjectionD9Device7_ok : proved 2601 2750 w16ProjectionD9Device7 := by
  change skewCheck 2601 2750 8500000 11 ⟨81,111,32,32,11,6,123⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device7_count w16ProjectionD9Device7_rank w16ProjectionD9Device7_left w16ProjectionD9Device7_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD9Device8 : Device := ⟨⟨69,94,28,28,10,4,120⟩, 8500000, 10⟩
private theorem w16ProjectionD9Device8_count : triStatsFast 94 28 28 10 = (16929, 909986, 295471) := by decide +kernel
private theorem w16ProjectionD9Device8_rank_0 : triRankChunk 69 28 28 10 70 25 0 = 226161 := by decide +kernel
private theorem w16ProjectionD9Device8_rank_1 : triRankChunk 69 28 28 10 25 0 226161 = 345726 := by decide +kernel
private theorem w16ProjectionD9Device8_rank : triRankFastB 69 94 28 28 10 = 345726 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device8_rank_0]
  exact w16ProjectionD9Device8_rank_1
private def cML_w16ProjectionD9Device8_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206, 208]
private def rIL_w16ProjectionD9Device8_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195]
private theorem cMF_w16ProjectionD9Device8_right : cFastB 28 28 10 122 28 28 = 209 := by decide +kernel
private theorem root_w16ProjectionD9Device8_right : Nat.sqrt 209 = 14 := by decide +kernel
private theorem cm_w16ProjectionD9Device8_right : buildCMid 28 28 10 122 (nmin (94 + 1) 28) 0 = cML_w16ProjectionD9Device8_right := by decide +kernel
private theorem rl_w16ProjectionD9Device8_right : buildRInf 4 209 200 1 = rIL_w16ProjectionD9Device8_right := by decide +kernel
private theorem w16ProjectionD9Device8_right_0 : pluckerChunk 94 28 28 10 122 4 14 cML_w16ProjectionD9Device8_right rIL_w16ProjectionD9Device8_right 209 26 124 0 0 = (135303, 932608) := by decide +kernel
private theorem w16ProjectionD9Device8_right_1 : pluckerChunk 94 28 28 10 122 4 14 cML_w16ProjectionD9Device8_right rIL_w16ProjectionD9Device8_right 209 26 98 135303 932608 = (479662, 6685977) := by decide +kernel
private theorem w16ProjectionD9Device8_right_2 : pluckerChunk 94 28 28 10 122 4 14 cML_w16ProjectionD9Device8_right rIL_w16ProjectionD9Device8_right 209 26 72 479662 6685977 = (688923, 15295851) := by decide +kernel
private theorem w16ProjectionD9Device8_right_3 : pluckerChunk 94 28 28 10 122 4 14 cML_w16ProjectionD9Device8_right rIL_w16ProjectionD9Device8_right 209 26 46 688923 15295851 = (758971, 19831211) := by decide +kernel
private theorem w16ProjectionD9Device8_right_4 : pluckerChunk 94 28 28 10 122 4 14 cML_w16ProjectionD9Device8_right rIL_w16ProjectionD9Device8_right 209 26 20 758971 19831211 = (760157, 19932518) := by decide +kernel
private theorem w16ProjectionD9Device8_right_5 : pluckerChunk 94 28 28 10 122 4 14 cML_w16ProjectionD9Device8_right rIL_w16ProjectionD9Device8_right 209 20 0 760157 19932518 = (760157, 19932518) := by decide +kernel
private theorem w16ProjectionD9Device8_right : pluckerUGFast 94 28 28 10 122 4 = (760157, 19932518) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device8_right root_w16ProjectionD9Device8_right cm_w16ProjectionD9Device8_right rl_w16ProjectionD9Device8_right
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device8_right_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device8_right_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device8_right_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device8_right_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device8_right_4]
  exact w16ProjectionD9Device8_right_5
private def cML_w16ProjectionD9Device8_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206, 208]
private def rIL_w16ProjectionD9Device8_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196]
private theorem cMF_w16ProjectionD9Device8_left : cFastB 28 28 10 122 28 28 = 209 := by decide +kernel
private theorem root_w16ProjectionD9Device8_left : Nat.sqrt 209 = 14 := by decide +kernel
private theorem cm_w16ProjectionD9Device8_left : buildCMid 28 28 10 122 (nmin (94 + 1) 28) 0 = cML_w16ProjectionD9Device8_left := by decide +kernel
private theorem rl_w16ProjectionD9Device8_left : buildRInf 10 209 200 1 = rIL_w16ProjectionD9Device8_left := by decide +kernel
private theorem w16ProjectionD9Device8_left_0 : pluckerChunk 94 28 28 10 122 10 14 cML_w16ProjectionD9Device8_left rIL_w16ProjectionD9Device8_left 209 26 124 0 0 = (125007, 1612048) := by decide +kernel
private theorem w16ProjectionD9Device8_left_1 : pluckerChunk 94 28 28 10 122 10 14 cML_w16ProjectionD9Device8_left rIL_w16ProjectionD9Device8_left 209 26 98 125007 1612048 = (428619, 8923815) := by decide +kernel
private theorem w16ProjectionD9Device8_left_2 : pluckerChunk 94 28 28 10 122 10 14 cML_w16ProjectionD9Device8_left rIL_w16ProjectionD9Device8_left 209 26 72 428619 8923815 = (593550, 17032071) := by decide +kernel
private theorem w16ProjectionD9Device8_left_3 : pluckerChunk 94 28 28 10 122 10 14 cML_w16ProjectionD9Device8_left rIL_w16ProjectionD9Device8_left 209 26 46 593550 17032071 = (626829, 19401732) := by decide +kernel
private theorem w16ProjectionD9Device8_left_4 : pluckerChunk 94 28 28 10 122 10 14 cML_w16ProjectionD9Device8_left rIL_w16ProjectionD9Device8_left 209 26 20 626829 19401732 = (626829, 19401732) := by decide +kernel
private theorem w16ProjectionD9Device8_left_5 : pluckerChunk 94 28 28 10 122 10 14 cML_w16ProjectionD9Device8_left rIL_w16ProjectionD9Device8_left 209 20 0 626829 19401732 = (626829, 19401732) := by decide +kernel
private theorem w16ProjectionD9Device8_left : pluckerUGFast 94 28 28 10 122 10 = (626829, 19401732) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device8_left root_w16ProjectionD9Device8_left cm_w16ProjectionD9Device8_left rl_w16ProjectionD9Device8_left
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device8_left_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device8_left_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device8_left_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device8_left_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device8_left_4]
  exact w16ProjectionD9Device8_left_5
theorem w16ProjectionD9Device8_ok : proved 2601 2750 w16ProjectionD9Device8 := by
  change skewCheck 2601 2750 8500000 10 ⟨69,94,28,28,10,4,120⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device8_count w16ProjectionD9Device8_rank w16ProjectionD9Device8_left w16ProjectionD9Device8_right (by decide +kernel)

def w16ProjectionD9Device9 : Device := ⟨⟨68,93,27,27,9,2,93⟩, 8500000, 9⟩
private theorem w16ProjectionD9Device9_count : triStatsFast 93 27 27 9 = (15295, 810825, 254760) := by decide +kernel
private theorem w16ProjectionD9Device9_rank_0 : triRankChunk 68 27 27 9 70 24 0 = 204509 := by decide +kernel
private theorem w16ProjectionD9Device9_rank_1 : triRankChunk 68 27 27 9 24 0 204509 = 307829 := by decide +kernel
private theorem w16ProjectionD9Device9_rank : triRankFastB 68 93 27 27 9 = 307829 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device9_rank_0]
  exact w16ProjectionD9Device9_rank_1
private def cML_w16ProjectionD9Device9_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 145, 154, 162, 169, 175, 180, 184, 187, 189]
private def rIL_w16ProjectionD9Device9_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187]
private theorem cMF_w16ProjectionD9Device9_right : cFastB 27 27 9 120 27 27 = 190 := by decide +kernel
private theorem root_w16ProjectionD9Device9_right : Nat.sqrt 190 = 13 := by decide +kernel
private theorem cm_w16ProjectionD9Device9_right : buildCMid 27 27 9 120 (nmin (93 + 1) 27) 0 = cML_w16ProjectionD9Device9_right := by decide +kernel
private theorem rl_w16ProjectionD9Device9_right : buildRInf 2 190 200 1 = rIL_w16ProjectionD9Device9_right := by decide +kernel
private theorem w16ProjectionD9Device9_right_0 : pluckerChunk 93 27 27 9 120 2 13 cML_w16ProjectionD9Device9_right rIL_w16ProjectionD9Device9_right 190 26 121 0 0 = (135305, 668874) := by decide +kernel
private theorem w16ProjectionD9Device9_right_1 : pluckerChunk 93 27 27 9 120 2 13 cML_w16ProjectionD9Device9_right rIL_w16ProjectionD9Device9_right 190 26 95 135305 668874 = (457784, 5368913) := by decide +kernel
private theorem w16ProjectionD9Device9_right_2 : pluckerChunk 93 27 27 9 120 2 13 cML_w16ProjectionD9Device9_right rIL_w16ProjectionD9Device9_right 190 26 69 457784 5368913 = (657958, 13100052) := by decide +kernel
private theorem w16ProjectionD9Device9_right_3 : pluckerChunk 93 27 27 9 120 2 13 cML_w16ProjectionD9Device9_right rIL_w16ProjectionD9Device9_right 190 26 43 657958 13100052 = (730982, 17660287) := by decide +kernel
private theorem w16ProjectionD9Device9_right_4 : pluckerChunk 93 27 27 9 120 2 13 cML_w16ProjectionD9Device9_right rIL_w16ProjectionD9Device9_right 190 26 17 730982 17660287 = (733257, 17848271) := by decide +kernel
private theorem w16ProjectionD9Device9_right_5 : pluckerChunk 93 27 27 9 120 2 13 cML_w16ProjectionD9Device9_right rIL_w16ProjectionD9Device9_right 190 17 0 733257 17848271 = (733257, 17848271) := by decide +kernel
private theorem w16ProjectionD9Device9_right : pluckerUGFast 93 27 27 9 120 2 = (733257, 17848271) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device9_right root_w16ProjectionD9Device9_right cm_w16ProjectionD9Device9_right rl_w16ProjectionD9Device9_right
  rw [show 27 + 120 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device9_right_0]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device9_right_1]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device9_right_2]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device9_right_3]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device9_right_4]
  exact w16ProjectionD9Device9_right_5
private def cML_w16ProjectionD9Device9_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 145, 154, 162, 169, 175, 180, 184, 187, 189]
private def rIL_w16ProjectionD9Device9_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189]
private theorem cMF_w16ProjectionD9Device9_left : cFastB 27 27 9 120 27 27 = 190 := by decide +kernel
private theorem root_w16ProjectionD9Device9_left : Nat.sqrt 190 = 13 := by decide +kernel
private theorem cm_w16ProjectionD9Device9_left : buildCMid 27 27 9 120 (nmin (93 + 1) 27) 0 = cML_w16ProjectionD9Device9_left := by decide +kernel
private theorem rl_w16ProjectionD9Device9_left : buildRInf 9 190 200 1 = rIL_w16ProjectionD9Device9_left := by decide +kernel
private theorem w16ProjectionD9Device9_left_0 : pluckerChunk 93 27 27 9 120 9 13 cML_w16ProjectionD9Device9_left rIL_w16ProjectionD9Device9_left 190 26 121 0 0 = (123420, 1475960) := by decide +kernel
private theorem w16ProjectionD9Device9_left_1 : pluckerChunk 93 27 27 9 120 9 13 cML_w16ProjectionD9Device9_left rIL_w16ProjectionD9Device9_left 190 26 95 123420 1475960 = (398585, 8057154) := by decide +kernel
private theorem w16ProjectionD9Device9_left_2 : pluckerChunk 93 27 27 9 120 9 13 cML_w16ProjectionD9Device9_left rIL_w16ProjectionD9Device9_left 190 26 69 398585 8057154 = (546213, 15305135) := by decide +kernel
private theorem w16ProjectionD9Device9_left_3 : pluckerChunk 93 27 27 9 120 9 13 cML_w16ProjectionD9Device9_left rIL_w16ProjectionD9Device9_left 190 26 43 546213 15305135 = (574836, 17337182) := by decide +kernel
private theorem w16ProjectionD9Device9_left_4 : pluckerChunk 93 27 27 9 120 9 13 cML_w16ProjectionD9Device9_left rIL_w16ProjectionD9Device9_left 190 26 17 574836 17337182 = (574836, 17337182) := by decide +kernel
private theorem w16ProjectionD9Device9_left_5 : pluckerChunk 93 27 27 9 120 9 13 cML_w16ProjectionD9Device9_left rIL_w16ProjectionD9Device9_left 190 17 0 574836 17337182 = (574836, 17337182) := by decide +kernel
private theorem w16ProjectionD9Device9_left : pluckerUGFast 93 27 27 9 120 9 = (574836, 17337182) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device9_left root_w16ProjectionD9Device9_left cm_w16ProjectionD9Device9_left rl_w16ProjectionD9Device9_left
  rw [show 27 + 120 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device9_left_0]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device9_left_1]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device9_left_2]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device9_left_3]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device9_left_4]
  exact w16ProjectionD9Device9_left_5
theorem w16ProjectionD9Device9_ok : proved 2601 2750 w16ProjectionD9Device9 := by
  change skewCheck 2601 2750 8500000 9 ⟨68,93,27,27,9,2,93⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device9_count w16ProjectionD9Device9_rank w16ProjectionD9Device9_left w16ProjectionD9Device9_right (by decide +kernel)

def w16ProjectionD9Device10 : Device := ⟨⟨87,119,36,36,13,4,90⟩, 8500000, 13⟩
private theorem w16ProjectionD9Device10_count : triStatsFast 119 36 36 13 = (34272, 2336852, 771694) := by decide +kernel
private theorem w16ProjectionD9Device10_rank_0 : triRankChunk 87 36 36 13 70 50 0 = 287053 := by decide +kernel
private theorem w16ProjectionD9Device10_rank_1 : triRankChunk 87 36 36 13 50 0 287053 = 873065 := by decide +kernel
private theorem w16ProjectionD9Device10_rank : triRankFastB 87 119 36 36 13 = 873065 := by
  apply triRankFastB_of_chunk
  rw [show 119 + 1 = 70 + 50 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device10_rank_0]
  exact w16ProjectionD9Device10_rank_1
private def cML_w16ProjectionD9Device10_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_w16ProjectionD9Device10_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331]
private theorem cMF_w16ProjectionD9Device10_right : cFastB 36 36 13 155 36 36 = 336 := by decide +kernel
private theorem root_w16ProjectionD9Device10_right : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_w16ProjectionD9Device10_right : buildCMid 36 36 13 155 (nmin (119 + 1) 36) 0 = cML_w16ProjectionD9Device10_right := by decide +kernel
private theorem rl_w16ProjectionD9Device10_right : buildRInf 4 336 200 1 = rIL_w16ProjectionD9Device10_right := by decide +kernel
private theorem w16ProjectionD9Device10_right_0 : pluckerChunk 119 36 36 13 155 4 18 cML_w16ProjectionD9Device10_right rIL_w16ProjectionD9Device10_right 336 26 165 0 0 = (179592, 1228548) := by decide +kernel
private theorem w16ProjectionD9Device10_right_1 : pluckerChunk 119 36 36 13 155 4 18 cML_w16ProjectionD9Device10_right rIL_w16ProjectionD9Device10_right 336 26 139 179592 1228548 = (898228, 10227503) := by decide +kernel
private theorem w16ProjectionD9Device10_right_2 : pluckerChunk 119 36 36 13 155 4 18 cML_w16ProjectionD9Device10_right rIL_w16ProjectionD9Device10_right 336 26 113 898228 10227503 = (1493181, 29943820) := by decide +kernel
private theorem w16ProjectionD9Device10_right_3 : pluckerChunk 119 36 36 13 155 4 18 cML_w16ProjectionD9Device10_right rIL_w16ProjectionD9Device10_right 336 26 87 1493181 29943820 = (1861237, 51521142) := by decide +kernel
private theorem w16ProjectionD9Device10_right_4 : pluckerChunk 119 36 36 13 155 4 18 cML_w16ProjectionD9Device10_right rIL_w16ProjectionD9Device10_right 336 26 61 1861237 51521142 = (2004826, 63419631) := by decide +kernel
private theorem w16ProjectionD9Device10_right_5 : pluckerChunk 119 36 36 13 155 4 18 cML_w16ProjectionD9Device10_right rIL_w16ProjectionD9Device10_right 336 26 35 2004826 63419631 = (2013212, 64290990) := by decide +kernel
private theorem w16ProjectionD9Device10_right_6 : pluckerChunk 119 36 36 13 155 4 18 cML_w16ProjectionD9Device10_right rIL_w16ProjectionD9Device10_right 336 26 9 2013212 64290990 = (2013212, 64290990) := by decide +kernel
private theorem w16ProjectionD9Device10_right_7 : pluckerChunk 119 36 36 13 155 4 18 cML_w16ProjectionD9Device10_right rIL_w16ProjectionD9Device10_right 336 9 0 2013212 64290990 = (2013212, 64290990) := by decide +kernel
private theorem w16ProjectionD9Device10_right : pluckerUGFast 119 36 36 13 155 4 = (2013212, 64290990) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device10_right root_w16ProjectionD9Device10_right cm_w16ProjectionD9Device10_right rl_w16ProjectionD9Device10_right
  rw [show 36 + 155 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device10_right_0]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device10_right_1]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device10_right_2]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device10_right_3]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device10_right_4]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device10_right_5]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device10_right_6]
  exact w16ProjectionD9Device10_right_7
private def cML_w16ProjectionD9Device10_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_w16ProjectionD9Device10_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327]
private theorem cMF_w16ProjectionD9Device10_left : cFastB 36 36 13 155 36 36 = 336 := by decide +kernel
private theorem root_w16ProjectionD9Device10_left : Nat.sqrt 336 = 18 := by decide +kernel
private theorem cm_w16ProjectionD9Device10_left : buildCMid 36 36 13 155 (nmin (119 + 1) 36) 0 = cML_w16ProjectionD9Device10_left := by decide +kernel
private theorem rl_w16ProjectionD9Device10_left : buildRInf 13 336 200 1 = rIL_w16ProjectionD9Device10_left := by decide +kernel
private theorem w16ProjectionD9Device10_left_0 : pluckerChunk 119 36 36 13 155 13 18 cML_w16ProjectionD9Device10_left rIL_w16ProjectionD9Device10_left 336 26 165 0 0 = (164031, 2598798) := by decide +kernel
private theorem w16ProjectionD9Device10_left_1 : pluckerChunk 119 36 36 13 155 13 18 cML_w16ProjectionD9Device10_left rIL_w16ProjectionD9Device10_left 336 26 139 164031 2598798 = (800081, 17074099) := by decide +kernel
private theorem w16ProjectionD9Device10_left_2 : pluckerChunk 119 36 36 13 155 13 18 cML_w16ProjectionD9Device10_left rIL_w16ProjectionD9Device10_left 336 26 113 800081 17074099 = (1283863, 39294869) := by decide +kernel
private theorem w16ProjectionD9Device10_left_3 : pluckerChunk 119 36 36 13 155 13 18 cML_w16ProjectionD9Device10_left rIL_w16ProjectionD9Device10_left 336 26 87 1283863 39294869 = (1540509, 57598894) := by decide +kernel
private theorem w16ProjectionD9Device10_left_4 : pluckerChunk 119 36 36 13 155 13 18 cML_w16ProjectionD9Device10_left rIL_w16ProjectionD9Device10_left 336 26 61 1540509 57598894 = (1590244, 62270748) := by decide +kernel
private theorem w16ProjectionD9Device10_left_5 : pluckerChunk 119 36 36 13 155 13 18 cML_w16ProjectionD9Device10_left rIL_w16ProjectionD9Device10_left 336 26 35 1590244 62270748 = (1590244, 62270748) := by decide +kernel
private theorem w16ProjectionD9Device10_left_6 : pluckerChunk 119 36 36 13 155 13 18 cML_w16ProjectionD9Device10_left rIL_w16ProjectionD9Device10_left 336 26 9 1590244 62270748 = (1590244, 62270748) := by decide +kernel
private theorem w16ProjectionD9Device10_left_7 : pluckerChunk 119 36 36 13 155 13 18 cML_w16ProjectionD9Device10_left rIL_w16ProjectionD9Device10_left 336 9 0 1590244 62270748 = (1590244, 62270748) := by decide +kernel
private theorem w16ProjectionD9Device10_left : pluckerUGFast 119 36 36 13 155 13 = (1590244, 62270748) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device10_left root_w16ProjectionD9Device10_left cm_w16ProjectionD9Device10_left rl_w16ProjectionD9Device10_left
  rw [show 36 + 155 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device10_left_0]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device10_left_1]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device10_left_2]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device10_left_3]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device10_left_4]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device10_left_5]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device10_left_6]
  exact w16ProjectionD9Device10_left_7
theorem w16ProjectionD9Device10_ok : proved 2601 2750 w16ProjectionD9Device10 := by
  change skewCheck 2601 2750 8500000 13 ⟨87,119,36,36,13,4,90⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device10_count w16ProjectionD9Device10_rank w16ProjectionD9Device10_left w16ProjectionD9Device10_right (by decide +kernel)

def w16ProjectionD9Device11 : Device := ⟨⟨92,126,37,37,13,16,257⟩, 8500000, 13⟩
private theorem w16ProjectionD9Device11_count : triStatsFast 126 37 37 13 = (37975, 2731750, 876120) := by decide +kernel
private theorem w16ProjectionD9Device11_rank_0 : triRankChunk 92 37 37 13 70 57 0 = 276460 := by decide +kernel
private theorem w16ProjectionD9Device11_rank_1 : triRankChunk 92 37 37 13 57 0 276460 = 1026161 := by decide +kernel
private theorem w16ProjectionD9Device11_rank : triRankFastB 92 126 37 37 13 = 1026161 := by
  apply triRankFastB_of_chunk
  rw [show 126 + 1 = 70 + 57 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device11_rank_0]
  exact w16ProjectionD9Device11_rank_1
private def cML_w16ProjectionD9Device11_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 272, 284, 295, 305, 314, 322, 329, 335, 340, 344, 347, 349]
private def rIL_w16ProjectionD9Device11_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348]
private theorem cMF_w16ProjectionD9Device11_right : cFastB 37 37 13 163 37 37 = 350 := by decide +kernel
private theorem root_w16ProjectionD9Device11_right : Nat.sqrt 350 = 18 := by decide +kernel
private theorem cm_w16ProjectionD9Device11_right : buildCMid 37 37 13 163 (nmin (126 + 1) 37) 0 = cML_w16ProjectionD9Device11_right := by decide +kernel
private theorem rl_w16ProjectionD9Device11_right : buildRInf 16 350 200 1 = rIL_w16ProjectionD9Device11_right := by decide +kernel
private theorem w16ProjectionD9Device11_right_0 : pluckerChunk 126 37 37 13 163 16 18 cML_w16ProjectionD9Device11_right rIL_w16ProjectionD9Device11_right 350 26 174 0 0 = (170947, 3221007) := by decide +kernel
private theorem w16ProjectionD9Device11_right_1 : pluckerChunk 126 37 37 13 163 16 18 cML_w16ProjectionD9Device11_right rIL_w16ProjectionD9Device11_right 350 26 148 170947 3221007 = (856206, 20692737) := by decide +kernel
private theorem w16ProjectionD9Device11_right_2 : pluckerChunk 126 37 37 13 163 16 18 cML_w16ProjectionD9Device11_right rIL_w16ProjectionD9Device11_right 350 26 122 856206 20692737 = (1397292, 46902908) := by decide +kernel
private theorem w16ProjectionD9Device11_right_3 : pluckerChunk 126 37 37 13 163 16 18 cML_w16ProjectionD9Device11_right rIL_w16ProjectionD9Device11_right 350 26 96 1397292 46902908 = (1701778, 69426851) := by decide +kernel
private theorem w16ProjectionD9Device11_right_4 : pluckerChunk 126 37 37 13 163 16 18 cML_w16ProjectionD9Device11_right rIL_w16ProjectionD9Device11_right 350 26 70 1701778 69426851 = (1779659, 77013993) := by decide +kernel
private theorem w16ProjectionD9Device11_right_5 : pluckerChunk 126 37 37 13 163 16 18 cML_w16ProjectionD9Device11_right rIL_w16ProjectionD9Device11_right 350 26 44 1779659 77013993 = (1779692, 77018059) := by decide +kernel
private theorem w16ProjectionD9Device11_right_6 : pluckerChunk 126 37 37 13 163 16 18 cML_w16ProjectionD9Device11_right rIL_w16ProjectionD9Device11_right 350 26 18 1779692 77018059 = (1779692, 77018059) := by decide +kernel
private theorem w16ProjectionD9Device11_right_7 : pluckerChunk 126 37 37 13 163 16 18 cML_w16ProjectionD9Device11_right rIL_w16ProjectionD9Device11_right 350 18 0 1779692 77018059 = (1779692, 77018059) := by decide +kernel
private theorem w16ProjectionD9Device11_right : pluckerUGFast 126 37 37 13 163 16 = (1779692, 77018059) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device11_right root_w16ProjectionD9Device11_right cm_w16ProjectionD9Device11_right rl_w16ProjectionD9Device11_right
  rw [show 37 + 163 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device11_right_0]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device11_right_1]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device11_right_2]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device11_right_3]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device11_right_4]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device11_right_5]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device11_right_6]
  exact w16ProjectionD9Device11_right_7
private def cML_w16ProjectionD9Device11_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 272, 284, 295, 305, 314, 322, 329, 335, 340, 344, 347, 349]
private def rIL_w16ProjectionD9Device11_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327]
private theorem cMF_w16ProjectionD9Device11_left : cFastB 37 37 13 163 37 37 = 350 := by decide +kernel
private theorem root_w16ProjectionD9Device11_left : Nat.sqrt 350 = 18 := by decide +kernel
private theorem cm_w16ProjectionD9Device11_left : buildCMid 37 37 13 163 (nmin (126 + 1) 37) 0 = cML_w16ProjectionD9Device11_left := by decide +kernel
private theorem rl_w16ProjectionD9Device11_left : buildRInf 13 350 200 1 = rIL_w16ProjectionD9Device11_left := by decide +kernel
private theorem w16ProjectionD9Device11_left_0 : pluckerChunk 126 37 37 13 163 13 18 cML_w16ProjectionD9Device11_left rIL_w16ProjectionD9Device11_left 350 26 174 0 0 = (176134, 2790192) := by decide +kernel
private theorem w16ProjectionD9Device11_left_1 : pluckerChunk 126 37 37 13 163 13 18 cML_w16ProjectionD9Device11_left rIL_w16ProjectionD9Device11_left 350 26 148 176134 2790192 = (886936, 18701168) := by decide +kernel
private theorem w16ProjectionD9Device11_left_2 : pluckerChunk 126 37 37 13 163 13 18 cML_w16ProjectionD9Device11_left rIL_w16ProjectionD9Device11_left 350 26 122 886936 18701168 = (1457532, 44496483) := by decide +kernel
private theorem w16ProjectionD9Device11_left_3 : pluckerChunk 126 37 37 13 163 13 18 cML_w16ProjectionD9Device11_left rIL_w16ProjectionD9Device11_left 350 26 96 1457532 44496483 = (1791528, 68140090) := by decide +kernel
private theorem w16ProjectionD9Device11_left_4 : pluckerChunk 126 37 37 13 163 13 18 cML_w16ProjectionD9Device11_left rIL_w16ProjectionD9Device11_left 350 26 70 1791528 68140090 = (1894139, 77862825) := by decide +kernel
private theorem w16ProjectionD9Device11_left_5 : pluckerChunk 126 37 37 13 163 13 18 cML_w16ProjectionD9Device11_left rIL_w16ProjectionD9Device11_left 350 26 44 1894139 77862825 = (1894960, 77959797) := by decide +kernel
private theorem w16ProjectionD9Device11_left_6 : pluckerChunk 126 37 37 13 163 13 18 cML_w16ProjectionD9Device11_left rIL_w16ProjectionD9Device11_left 350 26 18 1894960 77959797 = (1894960, 77959797) := by decide +kernel
private theorem w16ProjectionD9Device11_left_7 : pluckerChunk 126 37 37 13 163 13 18 cML_w16ProjectionD9Device11_left rIL_w16ProjectionD9Device11_left 350 18 0 1894960 77959797 = (1894960, 77959797) := by decide +kernel
private theorem w16ProjectionD9Device11_left : pluckerUGFast 126 37 37 13 163 13 = (1894960, 77959797) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device11_left root_w16ProjectionD9Device11_left cm_w16ProjectionD9Device11_left rl_w16ProjectionD9Device11_left
  rw [show 37 + 163 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device11_left_0]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device11_left_1]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device11_left_2]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device11_left_3]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device11_left_4]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device11_left_5]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device11_left_6]
  exact w16ProjectionD9Device11_left_7
theorem w16ProjectionD9Device11_ok : proved 2601 2750 w16ProjectionD9Device11 := by
  change skewCheck 2601 2750 8500000 13 ⟨92,126,37,37,13,16,257⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device11_count w16ProjectionD9Device11_rank w16ProjectionD9Device11_left w16ProjectionD9Device11_right (by decide +kernel)

def w16ProjectionD9Device12 : Device := ⟨⟨89,122,35,35,12,11,176⟩, 8500000, 12⟩
private theorem w16ProjectionD9Device12_count : triStatsFast 122 35 35 12 = (32916, 2286232, 715806) := by decide +kernel
private theorem w16ProjectionD9Device12_rank_0 : triRankChunk 89 35 35 12 70 53 0 = 252797 := by decide +kernel
private theorem w16ProjectionD9Device12_rank_1 : triRankChunk 89 35 35 12 53 0 252797 = 863329 := by decide +kernel
private theorem w16ProjectionD9Device12_rank : triRankFastB 89 122 35 35 12 = 863329 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device12_rank_0]
  exact w16ProjectionD9Device12_rank_1
private def cML_w16ProjectionD9Device12_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_w16ProjectionD9Device12_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308]
private theorem cMF_w16ProjectionD9Device12_right : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_w16ProjectionD9Device12_right : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_w16ProjectionD9Device12_right : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_w16ProjectionD9Device12_right := by decide +kernel
private theorem rl_w16ProjectionD9Device12_right : buildRInf 11 312 200 1 = rIL_w16ProjectionD9Device12_right := by decide +kernel
private theorem w16ProjectionD9Device12_right_0 : pluckerChunk 122 35 35 12 157 11 17 cML_w16ProjectionD9Device12_right rIL_w16ProjectionD9Device12_right 312 26 166 0 0 = (172676, 2390156) := by decide +kernel
private theorem w16ProjectionD9Device12_right_1 : pluckerChunk 122 35 35 12 157 11 17 cML_w16ProjectionD9Device12_right rIL_w16ProjectionD9Device12_right 312 26 140 172676 2390156 = (810251, 15937037) := by decide +kernel
private theorem w16ProjectionD9Device12_right_2 : pluckerChunk 122 35 35 12 157 11 17 cML_w16ProjectionD9Device12_right rIL_w16ProjectionD9Device12_right 312 26 114 810251 15937037 = (1297569, 37754651) := by decide +kernel
private theorem w16ProjectionD9Device12_right_3 : pluckerChunk 122 35 35 12 157 11 17 cML_w16ProjectionD9Device12_right rIL_w16ProjectionD9Device12_right 312 26 88 1297569 37754651 = (1573975, 57177873) := by decide +kernel
private theorem w16ProjectionD9Device12_right_4 : pluckerChunk 122 35 35 12 157 11 17 cML_w16ProjectionD9Device12_right rIL_w16ProjectionD9Device12_right 312 26 62 1573975 57177873 = (1647488, 64063213) := by decide +kernel
private theorem w16ProjectionD9Device12_right_5 : pluckerChunk 122 35 35 12 157 11 17 cML_w16ProjectionD9Device12_right rIL_w16ProjectionD9Device12_right 312 26 36 1647488 64063213 = (1647600, 64076409) := by decide +kernel
private theorem w16ProjectionD9Device12_right_6 : pluckerChunk 122 35 35 12 157 11 17 cML_w16ProjectionD9Device12_right rIL_w16ProjectionD9Device12_right 312 26 10 1647600 64076409 = (1647600, 64076409) := by decide +kernel
private theorem w16ProjectionD9Device12_right_7 : pluckerChunk 122 35 35 12 157 11 17 cML_w16ProjectionD9Device12_right rIL_w16ProjectionD9Device12_right 312 10 0 1647600 64076409 = (1647600, 64076409) := by decide +kernel
private theorem w16ProjectionD9Device12_right : pluckerUGFast 122 35 35 12 157 11 = (1647600, 64076409) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device12_right root_w16ProjectionD9Device12_right cm_w16ProjectionD9Device12_right rl_w16ProjectionD9Device12_right
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device12_right_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device12_right_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device12_right_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device12_right_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device12_right_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device12_right_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device12_right_6]
  exact w16ProjectionD9Device12_right_7
private def cML_w16ProjectionD9Device12_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_w16ProjectionD9Device12_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem cMF_w16ProjectionD9Device12_left : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_w16ProjectionD9Device12_left : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_w16ProjectionD9Device12_left : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_w16ProjectionD9Device12_left := by decide +kernel
private theorem rl_w16ProjectionD9Device12_left : buildRInf 12 312 200 1 = rIL_w16ProjectionD9Device12_left := by decide +kernel
private theorem w16ProjectionD9Device12_left_0 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD9Device12_left rIL_w16ProjectionD9Device12_left 312 26 166 0 0 = (170947, 2537219) := by decide +kernel
private theorem w16ProjectionD9Device12_left_1 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD9Device12_left rIL_w16ProjectionD9Device12_left 312 26 140 170947 2537219 = (800363, 16587923) := by decide +kernel
private theorem w16ProjectionD9Device12_left_2 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD9Device12_left rIL_w16ProjectionD9Device12_left 312 26 114 800363 16587923 = (1278295, 38538033) := by decide +kernel
private theorem w16ProjectionD9Device12_left_3 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD9Device12_left rIL_w16ProjectionD9Device12_left 312 26 88 1278295 38538033 = (1545315, 57605679) := by decide +kernel
private theorem w16ProjectionD9Device12_left_4 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD9Device12_left rIL_w16ProjectionD9Device12_left 312 26 62 1545315 57605679 = (1611297, 63847003) := by decide +kernel
private theorem w16ProjectionD9Device12_left_5 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD9Device12_left rIL_w16ProjectionD9Device12_left 312 26 36 1611297 63847003 = (1611314, 63849041) := by decide +kernel
private theorem w16ProjectionD9Device12_left_6 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD9Device12_left rIL_w16ProjectionD9Device12_left 312 26 10 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem w16ProjectionD9Device12_left_7 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD9Device12_left rIL_w16ProjectionD9Device12_left 312 10 0 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem w16ProjectionD9Device12_left : pluckerUGFast 122 35 35 12 157 12 = (1611314, 63849041) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device12_left root_w16ProjectionD9Device12_left cm_w16ProjectionD9Device12_left rl_w16ProjectionD9Device12_left
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device12_left_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device12_left_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device12_left_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device12_left_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device12_left_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device12_left_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device12_left_6]
  exact w16ProjectionD9Device12_left_7
theorem w16ProjectionD9Device12_ok : proved 2601 2750 w16ProjectionD9Device12 := by
  change skewCheck 2601 2750 8500000 12 ⟨89,122,35,35,12,11,176⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device12_count w16ProjectionD9Device12_rank w16ProjectionD9Device12_left w16ProjectionD9Device12_right (by decide +kernel)

def w16ProjectionD9Device13 : Device := ⟨⟨121,166,47,47,16,31,431⟩, 25000000, 16⟩
private theorem w16ProjectionD9Device13_count : triStatsFast 166 47 47 16 = (78064, 7366848, 2282488) := by decide +kernel
private theorem w16ProjectionD9Device13_rank_0 : triRankChunk 121 47 47 16 70 97 0 = 296319 := by decide +kernel
private theorem w16ProjectionD9Device13_rank_1 : triRankChunk 121 47 47 16 70 27 296319 = 2430489 := by decide +kernel
private theorem w16ProjectionD9Device13_rank_2 : triRankChunk 121 47 47 16 27 0 2430489 = 2779975 := by decide +kernel
private theorem w16ProjectionD9Device13_rank : triRankFastB 121 166 47 47 16 = 2779975 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 70 + 97 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device13_rank_0]
  rw [show 97 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device13_rank_1]
  exact w16ProjectionD9Device13_rank_2
private def cML_w16ProjectionD9Device13_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 357, 374, 391, 408, 424, 439, 453, 466, 478, 489, 499, 508, 516, 523, 529, 534, 538, 541, 543]
private def rIL_w16ProjectionD9Device13_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507]
private theorem cMF_w16ProjectionD9Device13_right : cFastB 47 47 16 213 47 47 = 544 := by decide +kernel
private theorem root_w16ProjectionD9Device13_right : Nat.sqrt 544 = 23 := by decide +kernel
private theorem cm_w16ProjectionD9Device13_right : buildCMid 47 47 16 213 (nmin (166 + 1) 47) 0 = cML_w16ProjectionD9Device13_right := by decide +kernel
private theorem rl_w16ProjectionD9Device13_right : buildRInf 31 544 200 1 = rIL_w16ProjectionD9Device13_right := by decide +kernel
private theorem w16ProjectionD9Device13_right_0 : pluckerChunk 166 47 47 16 213 31 23 cML_w16ProjectionD9Device13_right rIL_w16ProjectionD9Device13_right 544 26 234 0 0 = (214172, 7246812) := by decide +kernel
private theorem w16ProjectionD9Device13_right_1 : pluckerChunk 166 47 47 16 213 31 23 cML_w16ProjectionD9Device13_right rIL_w16ProjectionD9Device13_right 544 26 208 214172 7246812 = (1336831, 49225697) := by decide +kernel
private theorem w16ProjectionD9Device13_right_2 : pluckerChunk 166 47 47 16 213 31 23 cML_w16ProjectionD9Device13_right rIL_w16ProjectionD9Device13_right 544 26 182 1336831 49225697 = (2580723, 118021463) := by decide +kernel
private theorem w16ProjectionD9Device13_right_3 : pluckerChunk 166 47 47 16 213 31 23 cML_w16ProjectionD9Device13_right rIL_w16ProjectionD9Device13_right 544 26 156 2580723 118021463 = (3456871, 189167005) := by decide +kernel
private theorem w16ProjectionD9Device13_right_4 : pluckerChunk 166 47 47 16 213 31 23 cML_w16ProjectionD9Device13_right rIL_w16ProjectionD9Device13_right 544 26 130 3456871 189167005 = (3965275, 243539635) := by decide +kernel
private theorem w16ProjectionD9Device13_right_5 : pluckerChunk 166 47 47 16 213 31 23 cML_w16ProjectionD9Device13_right rIL_w16ProjectionD9Device13_right 544 26 104 3965275 243539635 = (4118090, 263652097) := by decide +kernel
private theorem w16ProjectionD9Device13_right_6 : pluckerChunk 166 47 47 16 213 31 23 cML_w16ProjectionD9Device13_right rIL_w16ProjectionD9Device13_right 544 26 78 4118090 263652097 = (4119386, 263855273) := by decide +kernel
private theorem w16ProjectionD9Device13_right_7 : pluckerChunk 166 47 47 16 213 31 23 cML_w16ProjectionD9Device13_right rIL_w16ProjectionD9Device13_right 544 26 52 4119386 263855273 = (4119386, 263855273) := by decide +kernel
private theorem w16ProjectionD9Device13_right_8 : pluckerChunk 166 47 47 16 213 31 23 cML_w16ProjectionD9Device13_right rIL_w16ProjectionD9Device13_right 544 26 26 4119386 263855273 = (4119386, 263855273) := by decide +kernel
private theorem w16ProjectionD9Device13_right_9 : pluckerChunk 166 47 47 16 213 31 23 cML_w16ProjectionD9Device13_right rIL_w16ProjectionD9Device13_right 544 26 0 4119386 263855273 = (4119386, 263855273) := by decide +kernel
private theorem w16ProjectionD9Device13_right : pluckerUGFast 166 47 47 16 213 31 = (4119386, 263855273) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device13_right root_w16ProjectionD9Device13_right cm_w16ProjectionD9Device13_right rl_w16ProjectionD9Device13_right
  rw [show 47 + 213 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device13_right_0]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device13_right_1]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device13_right_2]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device13_right_3]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device13_right_4]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device13_right_5]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device13_right_6]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device13_right_7]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device13_right_8]
  exact w16ProjectionD9Device13_right_9
private def cML_w16ProjectionD9Device13_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 357, 374, 391, 408, 424, 439, 453, 466, 478, 489, 499, 508, 516, 523, 529, 534, 538, 541, 543]
private def rIL_w16ProjectionD9Device13_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522]
private theorem cMF_w16ProjectionD9Device13_left : cFastB 47 47 16 213 47 47 = 544 := by decide +kernel
private theorem root_w16ProjectionD9Device13_left : Nat.sqrt 544 = 23 := by decide +kernel
private theorem cm_w16ProjectionD9Device13_left : buildCMid 47 47 16 213 (nmin (166 + 1) 47) 0 = cML_w16ProjectionD9Device13_left := by decide +kernel
private theorem rl_w16ProjectionD9Device13_left : buildRInf 16 544 200 1 = rIL_w16ProjectionD9Device13_left := by decide +kernel
private theorem w16ProjectionD9Device13_left_0 : pluckerChunk 166 47 47 16 213 16 23 cML_w16ProjectionD9Device13_left rIL_w16ProjectionD9Device13_left 544 26 234 0 0 = (240107, 4522167) := by decide +kernel
private theorem w16ProjectionD9Device13_left_1 : pluckerChunk 166 47 47 16 213 16 23 cML_w16ProjectionD9Device13_left rIL_w16ProjectionD9Device13_left 544 26 208 240107 4522167 = (1516805, 33035965) := by decide +kernel
private theorem w16ProjectionD9Device13_left_2 : pluckerChunk 166 47 47 16 213 16 23 cML_w16ProjectionD9Device13_left rIL_w16ProjectionD9Device13_left 544 26 182 1516805 33035965 = (2978949, 91354781) := by decide +kernel
private theorem w16ProjectionD9Device13_left_3 : pluckerChunk 166 47 47 16 213 16 23 cML_w16ProjectionD9Device13_left rIL_w16ProjectionD9Device13_left 544 26 156 2978949 91354781 = (4073471, 163367241) := by decide +kernel
private theorem w16ProjectionD9Device13_left_4 : pluckerChunk 166 47 47 16 213 16 23 cML_w16ProjectionD9Device13_left rIL_w16ProjectionD9Device13_left 544 26 130 4073471 163367241 = (4800249, 229962237) := by decide +kernel
private theorem w16ProjectionD9Device13_left_5 : pluckerChunk 166 47 47 16 213 16 23 cML_w16ProjectionD9Device13_left rIL_w16ProjectionD9Device13_left 544 26 104 4800249 229962237 = (5159364, 272025655) := by decide +kernel
private theorem w16ProjectionD9Device13_left_6 : pluckerChunk 166 47 47 16 213 16 23 cML_w16ProjectionD9Device13_left rIL_w16ProjectionD9Device13_left 544 26 78 5159364 272025655 = (5213550, 279640612) := by decide +kernel
private theorem w16ProjectionD9Device13_left_7 : pluckerChunk 166 47 47 16 213 16 23 cML_w16ProjectionD9Device13_left rIL_w16ProjectionD9Device13_left 544 26 52 5213550 279640612 = (5213550, 279640612) := by decide +kernel
private theorem w16ProjectionD9Device13_left_8 : pluckerChunk 166 47 47 16 213 16 23 cML_w16ProjectionD9Device13_left rIL_w16ProjectionD9Device13_left 544 26 26 5213550 279640612 = (5213550, 279640612) := by decide +kernel
private theorem w16ProjectionD9Device13_left_9 : pluckerChunk 166 47 47 16 213 16 23 cML_w16ProjectionD9Device13_left rIL_w16ProjectionD9Device13_left 544 26 0 5213550 279640612 = (5213550, 279640612) := by decide +kernel
private theorem w16ProjectionD9Device13_left : pluckerUGFast 166 47 47 16 213 16 = (5213550, 279640612) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device13_left root_w16ProjectionD9Device13_left cm_w16ProjectionD9Device13_left rl_w16ProjectionD9Device13_left
  rw [show 47 + 213 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device13_left_0]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device13_left_1]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device13_left_2]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device13_left_3]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device13_left_4]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device13_left_5]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device13_left_6]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device13_left_7]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device13_left_8]
  exact w16ProjectionD9Device13_left_9
theorem w16ProjectionD9Device13_ok : proved 2601 2750 w16ProjectionD9Device13 := by
  change skewCheck 2601 2750 25000000 16 ⟨121,166,47,47,16,31,431⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device13_count w16ProjectionD9Device13_rank w16ProjectionD9Device13_left w16ProjectionD9Device13_right (by decide +kernel)

def w16ProjectionD9Device14 : Device := ⟨⟨102,140,39,39,16,23,463⟩, 25000000, 16⟩
private theorem w16ProjectionD9Device14_count : triStatsFast 140 39 39 16 = (49572, 3938696, 1234744) := by decide +kernel
private theorem w16ProjectionD9Device14_rank_0 : triRankChunk 102 39 39 16 70 71 0 = 273595 := by decide +kernel
private theorem w16ProjectionD9Device14_rank_1 : triRankChunk 102 39 39 16 70 1 273595 = 1491206 := by decide +kernel
private theorem w16ProjectionD9Device14_rank_2 : triRankChunk 102 39 39 16 1 0 1491206 = 1491308 := by decide +kernel
private theorem w16ProjectionD9Device14_rank : triRankFastB 102 140 39 39 16 = 1491308 := by
  apply triRankFastB_of_chunk
  rw [show 140 + 1 = 70 + 71 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device14_rank_0]
  rw [show 71 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device14_rank_1]
  exact w16ProjectionD9Device14_rank_2
private def cML_w16ProjectionD9Device14_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_w16ProjectionD9Device14_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397]
private theorem cMF_w16ProjectionD9Device14_right : cFastB 39 39 16 179 39 39 = 408 := by decide +kernel
private theorem root_w16ProjectionD9Device14_right : Nat.sqrt 408 = 20 := by decide +kernel
private theorem cm_w16ProjectionD9Device14_right : buildCMid 39 39 16 179 (nmin (140 + 1) 39) 0 = cML_w16ProjectionD9Device14_right := by decide +kernel
private theorem rl_w16ProjectionD9Device14_right : buildRInf 23 408 200 1 = rIL_w16ProjectionD9Device14_right := by decide +kernel
private theorem w16ProjectionD9Device14_right_0 : pluckerChunk 140 39 39 16 179 23 20 cML_w16ProjectionD9Device14_right rIL_w16ProjectionD9Device14_right 408 26 192 0 0 = (183050, 4730060) := by decide +kernel
private theorem w16ProjectionD9Device14_right_1 : pluckerChunk 140 39 39 16 179 23 20 cML_w16ProjectionD9Device14_right rIL_w16ProjectionD9Device14_right 408 26 166 183050 4730060 = (1012014, 30788233) := by decide +kernel
private theorem w16ProjectionD9Device14_right_2 : pluckerChunk 140 39 39 16 179 23 20 cML_w16ProjectionD9Device14_right rIL_w16ProjectionD9Device14_right 408 26 140 1012014 30788233 = (1728522, 69070269) := by decide +kernel
private theorem w16ProjectionD9Device14_right_3 : pluckerChunk 140 39 39 16 179 23 20 cML_w16ProjectionD9Device14_right rIL_w16ProjectionD9Device14_right 408 26 114 1728522 69070269 = (2169222, 103929041) := by decide +kernel
private theorem w16ProjectionD9Device14_right_4 : pluckerChunk 140 39 39 16 179 23 20 cML_w16ProjectionD9Device14_right rIL_w16ProjectionD9Device14_right 408 26 88 2169222 103929041 = (2335899, 121218547) := by decide +kernel
private theorem w16ProjectionD9Device14_right_5 : pluckerChunk 140 39 39 16 179 23 20 cML_w16ProjectionD9Device14_right rIL_w16ProjectionD9Device14_right 408 26 62 2335899 121218547 = (2341584, 121936171) := by decide +kernel
private theorem w16ProjectionD9Device14_right_6 : pluckerChunk 140 39 39 16 179 23 20 cML_w16ProjectionD9Device14_right rIL_w16ProjectionD9Device14_right 408 26 36 2341584 121936171 = (2341584, 121936171) := by decide +kernel
private theorem w16ProjectionD9Device14_right_7 : pluckerChunk 140 39 39 16 179 23 20 cML_w16ProjectionD9Device14_right rIL_w16ProjectionD9Device14_right 408 26 10 2341584 121936171 = (2341584, 121936171) := by decide +kernel
private theorem w16ProjectionD9Device14_right_8 : pluckerChunk 140 39 39 16 179 23 20 cML_w16ProjectionD9Device14_right rIL_w16ProjectionD9Device14_right 408 10 0 2341584 121936171 = (2341584, 121936171) := by decide +kernel
private theorem w16ProjectionD9Device14_right : pluckerUGFast 140 39 39 16 179 23 = (2341584, 121936171) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device14_right root_w16ProjectionD9Device14_right cm_w16ProjectionD9Device14_right rl_w16ProjectionD9Device14_right
  rw [show 39 + 179 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device14_right_0]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device14_right_1]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device14_right_2]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device14_right_3]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device14_right_4]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device14_right_5]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device14_right_6]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device14_right_7]
  exact w16ProjectionD9Device14_right_8
private def cML_w16ProjectionD9Device14_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_w16ProjectionD9Device14_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404]
private theorem cMF_w16ProjectionD9Device14_left : cFastB 39 39 16 179 39 39 = 408 := by decide +kernel
private theorem root_w16ProjectionD9Device14_left : Nat.sqrt 408 = 20 := by decide +kernel
private theorem cm_w16ProjectionD9Device14_left : buildCMid 39 39 16 179 (nmin (140 + 1) 39) 0 = cML_w16ProjectionD9Device14_left := by decide +kernel
private theorem rl_w16ProjectionD9Device14_left : buildRInf 16 408 200 1 = rIL_w16ProjectionD9Device14_left := by decide +kernel
private theorem w16ProjectionD9Device14_left_0 : pluckerChunk 140 39 39 16 179 16 20 cML_w16ProjectionD9Device14_left rIL_w16ProjectionD9Device14_left 408 26 192 0 0 = (195153, 3676413) := by decide +kernel
private theorem w16ProjectionD9Device14_left_1 : pluckerChunk 140 39 39 16 179 16 20 cML_w16ProjectionD9Device14_left rIL_w16ProjectionD9Device14_left 408 26 166 195153 3676413 = (1088358, 25444365) := by decide +kernel
private theorem w16ProjectionD9Device14_left_2 : pluckerChunk 140 39 39 16 179 16 20 cML_w16ProjectionD9Device14_left rIL_w16ProjectionD9Device14_left 408 26 140 1088358 25444365 = (1880682, 62144717) := by decide +kernel
private theorem w16ProjectionD9Device14_left_3 : pluckerChunk 140 39 39 16 179 16 20 cML_w16ProjectionD9Device14_left rIL_w16ProjectionD9Device14_left 408 26 114 1880682 62144717 = (2397198, 99364237) := by decide +kernel
private theorem w16ProjectionD9Device14_left_4 : pluckerChunk 140 39 39 16 179 16 20 cML_w16ProjectionD9Device14_left rIL_w16ProjectionD9Device14_left 408 26 88 2397198 99364237 = (2637987, 122768694) := by decide +kernel
private theorem w16ProjectionD9Device14_left_5 : pluckerChunk 140 39 39 16 179 16 20 cML_w16ProjectionD9Device14_left rIL_w16ProjectionD9Device14_left 408 26 62 2637987 122768694 = (2663592, 125824325) := by decide +kernel
private theorem w16ProjectionD9Device14_left_6 : pluckerChunk 140 39 39 16 179 16 20 cML_w16ProjectionD9Device14_left rIL_w16ProjectionD9Device14_left 408 26 36 2663592 125824325 = (2663592, 125824325) := by decide +kernel
private theorem w16ProjectionD9Device14_left_7 : pluckerChunk 140 39 39 16 179 16 20 cML_w16ProjectionD9Device14_left rIL_w16ProjectionD9Device14_left 408 26 10 2663592 125824325 = (2663592, 125824325) := by decide +kernel
private theorem w16ProjectionD9Device14_left_8 : pluckerChunk 140 39 39 16 179 16 20 cML_w16ProjectionD9Device14_left rIL_w16ProjectionD9Device14_left 408 10 0 2663592 125824325 = (2663592, 125824325) := by decide +kernel
private theorem w16ProjectionD9Device14_left : pluckerUGFast 140 39 39 16 179 16 = (2663592, 125824325) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device14_left root_w16ProjectionD9Device14_left cm_w16ProjectionD9Device14_left rl_w16ProjectionD9Device14_left
  rw [show 39 + 179 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device14_left_0]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device14_left_1]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device14_left_2]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device14_left_3]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device14_left_4]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device14_left_5]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device14_left_6]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device14_left_7]
  exact w16ProjectionD9Device14_left_8
theorem w16ProjectionD9Device14_ok : proved 2601 2750 w16ProjectionD9Device14 := by
  change skewCheck 2601 2750 25000000 16 ⟨102,140,39,39,16,23,463⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device14_count w16ProjectionD9Device14_rank w16ProjectionD9Device14_left w16ProjectionD9Device14_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD9Device15 : Device := ⟨⟨95,130,38,38,13,10,141⟩, 8500000, 13⟩
private theorem w16ProjectionD9Device15_count : triStatsFast 130 38 38 13 = (40768, 3024021, 962234) := by decide +kernel
private theorem w16ProjectionD9Device15_rank_0 : triRankChunk 95 38 38 13 70 61 0 = 277991 := by decide +kernel
private theorem w16ProjectionD9Device15_rank_1 : triRankChunk 95 38 38 13 61 0 277991 = 1139680 := by decide +kernel
private theorem w16ProjectionD9Device15_rank : triRankFastB 95 130 38 38 13 = 1139680 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 70 + 61 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device15_rank_0]
  exact w16ProjectionD9Device15_rank_1
private def cML_w16ProjectionD9Device15_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 273, 286, 298, 309, 319, 328, 336, 343, 349, 354, 358, 361, 363]
private def rIL_w16ProjectionD9Device15_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341]
private theorem cMF_w16ProjectionD9Device15_right : cFastB 38 38 13 168 38 38 = 364 := by decide +kernel
private theorem root_w16ProjectionD9Device15_right : Nat.sqrt 364 = 19 := by decide +kernel
private theorem cm_w16ProjectionD9Device15_right : buildCMid 38 38 13 168 (nmin (130 + 1) 38) 0 = cML_w16ProjectionD9Device15_right := by decide +kernel
private theorem rl_w16ProjectionD9Device15_right : buildRInf 10 364 200 1 = rIL_w16ProjectionD9Device15_right := by decide +kernel
private theorem w16ProjectionD9Device15_right_0 : pluckerChunk 130 38 38 13 168 10 19 cML_w16ProjectionD9Device15_right rIL_w16ProjectionD9Device15_right 364 26 180 0 0 = (188237, 2416875) := by decide +kernel
private theorem w16ProjectionD9Device15_right_1 : pluckerChunk 130 38 38 13 168 10 19 cML_w16ProjectionD9Device15_right rIL_w16ProjectionD9Device15_right 364 26 154 188237 2416875 = (977363, 17256782) := by decide +kernel
private theorem w16ProjectionD9Device15_right_2 : pluckerChunk 130 38 38 13 168 10 19 cML_w16ProjectionD9Device15_right rIL_w16ProjectionD9Device15_right 364 26 128 977363 17256782 = (1645953, 44541494) := by decide +kernel
private theorem w16ProjectionD9Device15_right_3 : pluckerChunk 130 38 38 13 168 10 19 cML_w16ProjectionD9Device15_right rIL_w16ProjectionD9Device15_right 364 26 102 1645953 44541494 = (2068479, 72636054) := by decide +kernel
private theorem w16ProjectionD9Device15_right_4 : pluckerChunk 130 38 38 13 168 10 19 cML_w16ProjectionD9Device15_right rIL_w16ProjectionD9Device15_right 364 26 76 2068479 72636054 = (2245566, 88806313) := by decide +kernel
private theorem w16ProjectionD9Device15_right_5 : pluckerChunk 130 38 38 13 168 10 19 cML_w16ProjectionD9Device15_right rIL_w16ProjectionD9Device15_right 364 26 50 2245566 88806313 = (2257410, 90148144) := by decide +kernel
private theorem w16ProjectionD9Device15_right_6 : pluckerChunk 130 38 38 13 168 10 19 cML_w16ProjectionD9Device15_right rIL_w16ProjectionD9Device15_right 364 26 24 2257410 90148144 = (2257410, 90148144) := by decide +kernel
private theorem w16ProjectionD9Device15_right_7 : pluckerChunk 130 38 38 13 168 10 19 cML_w16ProjectionD9Device15_right rIL_w16ProjectionD9Device15_right 364 24 0 2257410 90148144 = (2257410, 90148144) := by decide +kernel
private theorem w16ProjectionD9Device15_right : pluckerUGFast 130 38 38 13 168 10 = (2257410, 90148144) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device15_right root_w16ProjectionD9Device15_right cm_w16ProjectionD9Device15_right rl_w16ProjectionD9Device15_right
  rw [show 38 + 168 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device15_right_0]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device15_right_1]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device15_right_2]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device15_right_3]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device15_right_4]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device15_right_5]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device15_right_6]
  exact w16ProjectionD9Device15_right_7
private def cML_w16ProjectionD9Device15_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 273, 286, 298, 309, 319, 328, 336, 343, 349, 354, 358, 361, 363]
private def rIL_w16ProjectionD9Device15_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352]
private theorem cMF_w16ProjectionD9Device15_left : cFastB 38 38 13 168 38 38 = 364 := by decide +kernel
private theorem root_w16ProjectionD9Device15_left : Nat.sqrt 364 = 19 := by decide +kernel
private theorem cm_w16ProjectionD9Device15_left : buildCMid 38 38 13 168 (nmin (130 + 1) 38) 0 = cML_w16ProjectionD9Device15_left := by decide +kernel
private theorem rl_w16ProjectionD9Device15_left : buildRInf 13 364 200 1 = rIL_w16ProjectionD9Device15_left := by decide +kernel
private theorem w16ProjectionD9Device15_left_0 : pluckerChunk 130 38 38 13 168 13 19 cML_w16ProjectionD9Device15_left rIL_w16ProjectionD9Device15_left 364 26 180 0 0 = (183050, 2899560) := by decide +kernel
private theorem w16ProjectionD9Device15_left_1 : pluckerChunk 130 38 38 13 168 13 19 cML_w16ProjectionD9Device15_left rIL_w16ProjectionD9Device15_left 364 26 154 183050 2899560 = (945047, 19683123) := by decide +kernel
private theorem w16ProjectionD9Device15_left_2 : pluckerChunk 130 38 38 13 168 13 19 cML_w16ProjectionD9Device15_left rIL_w16ProjectionD9Device15_left 364 26 128 945047 19683123 = (1579473, 47871985) := by decide +kernel
private theorem w16ProjectionD9Device15_left_3 : pluckerChunk 130 38 38 13 168 13 19 cML_w16ProjectionD9Device15_left rIL_w16ProjectionD9Device15_left 364 26 102 1579473 47871985 = (1967835, 75094167) := by decide +kernel
private theorem w16ProjectionD9Device15_left_4 : pluckerChunk 130 38 38 13 168 13 19 cML_w16ProjectionD9Device15_left rIL_w16ProjectionD9Device15_left 364 26 76 1967835 75094167 = (2111918, 88734056) := by decide +kernel
private theorem w16ProjectionD9Device15_left_5 : pluckerChunk 130 38 38 13 168 13 19 cML_w16ProjectionD9Device15_left rIL_w16ProjectionD9Device15_left 364 26 50 2111918 88734056 = (2116503, 89271115) := by decide +kernel
private theorem w16ProjectionD9Device15_left_6 : pluckerChunk 130 38 38 13 168 13 19 cML_w16ProjectionD9Device15_left rIL_w16ProjectionD9Device15_left 364 26 24 2116503 89271115 = (2116503, 89271115) := by decide +kernel
private theorem w16ProjectionD9Device15_left_7 : pluckerChunk 130 38 38 13 168 13 19 cML_w16ProjectionD9Device15_left rIL_w16ProjectionD9Device15_left 364 24 0 2116503 89271115 = (2116503, 89271115) := by decide +kernel
private theorem w16ProjectionD9Device15_left : pluckerUGFast 130 38 38 13 168 13 = (2116503, 89271115) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device15_left root_w16ProjectionD9Device15_left cm_w16ProjectionD9Device15_left rl_w16ProjectionD9Device15_left
  rw [show 38 + 168 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device15_left_0]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device15_left_1]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device15_left_2]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device15_left_3]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device15_left_4]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device15_left_5]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device15_left_6]
  exact w16ProjectionD9Device15_left_7
theorem w16ProjectionD9Device15_ok : proved 2601 2750 w16ProjectionD9Device15 := by
  change skewCheck 2601 2750 8500000 13 ⟨95,130,38,38,13,10,141⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device15_count w16ProjectionD9Device15_rank w16ProjectionD9Device15_left w16ProjectionD9Device15_right (by decide +kernel)

def w16ProjectionD9Device16 : Device := ⟨⟨83,113,33,33,12,6,116⟩, 8500000, 12⟩
private theorem w16ProjectionD9Device16_count : triStatsFast 113 33 33 12 = (27885, 1797796, 576407) := by decide +kernel
private theorem w16ProjectionD9Device16_rank_0 : triRankChunk 83 33 33 12 70 44 0 = 259749 := by decide +kernel
private theorem w16ProjectionD9Device16_rank_1 : triRankChunk 83 33 33 12 44 0 259749 = 686318 := by decide +kernel
private theorem w16ProjectionD9Device16_rank : triRankFastB 83 113 33 33 12 = 686318 := by
  apply triRankFastB_of_chunk
  rw [show 113 + 1 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device16_rank_0]
  exact w16ProjectionD9Device16_rank_1
private def cML_w16ProjectionD9Device16_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 220, 231, 241, 250, 258, 265, 271, 276, 280, 283, 285]
private def rIL_w16ProjectionD9Device16_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279]
private theorem cMF_w16ProjectionD9Device16_right : cFastB 33 33 12 146 33 33 = 286 := by decide +kernel
private theorem root_w16ProjectionD9Device16_right : Nat.sqrt 286 = 16 := by decide +kernel
private theorem cm_w16ProjectionD9Device16_right : buildCMid 33 33 12 146 (nmin (113 + 1) 33) 0 = cML_w16ProjectionD9Device16_right := by decide +kernel
private theorem rl_w16ProjectionD9Device16_right : buildRInf 6 286 200 1 = rIL_w16ProjectionD9Device16_right := by decide +kernel
private theorem w16ProjectionD9Device16_right_0 : pluckerChunk 113 33 33 12 146 6 16 cML_w16ProjectionD9Device16_right rIL_w16ProjectionD9Device16_right 286 26 153 0 0 = (165760, 1465820) := by decide +kernel
private theorem w16ProjectionD9Device16_right_1 : pluckerChunk 113 33 33 12 146 6 16 cML_w16ProjectionD9Device16_right rIL_w16ProjectionD9Device16_right 286 26 127 165760 1465820 = (740952, 10856227) := by decide +kernel
private theorem w16ProjectionD9Device16_right_2 : pluckerChunk 113 33 33 12 146 6 16 cML_w16ProjectionD9Device16_right rIL_w16ProjectionD9Device16_right 286 26 101 740952 10856227 = (1165012, 27662120) := by decide +kernel
private theorem w16ProjectionD9Device16_right_3 : pluckerChunk 113 33 33 12 146 6 16 cML_w16ProjectionD9Device16_right rIL_w16ProjectionD9Device16_right 286 26 75 1165012 27662120 = (1395736, 42642137) := by decide +kernel
private theorem w16ProjectionD9Device16_right_4 : pluckerChunk 113 33 33 12 146 6 16 cML_w16ProjectionD9Device16_right rIL_w16ProjectionD9Device16_right 286 26 49 1395736 42642137 = (1447554, 47176667) := by decide +kernel
private theorem w16ProjectionD9Device16_right_5 : pluckerChunk 113 33 33 12 146 6 16 cML_w16ProjectionD9Device16_right rIL_w16ProjectionD9Device16_right 286 26 23 1447554 47176667 = (1447561, 47177449) := by decide +kernel
private theorem w16ProjectionD9Device16_right_6 : pluckerChunk 113 33 33 12 146 6 16 cML_w16ProjectionD9Device16_right rIL_w16ProjectionD9Device16_right 286 23 0 1447561 47177449 = (1447561, 47177449) := by decide +kernel
private theorem w16ProjectionD9Device16_right : pluckerUGFast 113 33 33 12 146 6 = (1447561, 47177449) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device16_right root_w16ProjectionD9Device16_right cm_w16ProjectionD9Device16_right rl_w16ProjectionD9Device16_right
  rw [show 33 + 146 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device16_right_0]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device16_right_1]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device16_right_2]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device16_right_3]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device16_right_4]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device16_right_5]
  exact w16ProjectionD9Device16_right_6
private def cML_w16ProjectionD9Device16_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 220, 231, 241, 250, 258, 265, 271, 276, 280, 283, 285]
private def rIL_w16ProjectionD9Device16_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272]
private theorem cMF_w16ProjectionD9Device16_left : cFastB 33 33 12 146 33 33 = 286 := by decide +kernel
private theorem root_w16ProjectionD9Device16_left : Nat.sqrt 286 = 16 := by decide +kernel
private theorem cm_w16ProjectionD9Device16_left : buildCMid 33 33 12 146 (nmin (113 + 1) 33) 0 = cML_w16ProjectionD9Device16_left := by decide +kernel
private theorem rl_w16ProjectionD9Device16_left : buildRInf 12 286 200 1 = rIL_w16ProjectionD9Device16_left := by decide +kernel
private theorem w16ProjectionD9Device16_left_0 : pluckerChunk 113 33 33 12 146 12 16 cML_w16ProjectionD9Device16_left rIL_w16ProjectionD9Device16_left 286 26 153 0 0 = (155386, 2306702) := by decide +kernel
private theorem w16ProjectionD9Device16_left_1 : pluckerChunk 113 33 33 12 146 12 16 cML_w16ProjectionD9Device16_left rIL_w16ProjectionD9Device16_left 286 26 127 155386 2306702 = (681409, 14500720) := by decide +kernel
private theorem w16ProjectionD9Device16_left_2 : pluckerChunk 113 33 33 12 146 12 16 cML_w16ProjectionD9Device16_left rIL_w16ProjectionD9Device16_left 286 26 101 681409 14500720 = (1047697, 31864937) := by decide +kernel
private theorem w16ProjectionD9Device16_left_3 : pluckerChunk 113 33 33 12 146 12 16 cML_w16ProjectionD9Device16_left rIL_w16ProjectionD9Device16_left 286 26 75 1047697 31864937 = (1220654, 44399443) := by decide +kernel
private theorem w16ProjectionD9Device16_left_4 : pluckerChunk 113 33 33 12 146 12 16 cML_w16ProjectionD9Device16_left rIL_w16ProjectionD9Device16_left 286 26 49 1220654 44399443 = (1239074, 46131740) := by decide +kernel
private theorem w16ProjectionD9Device16_left_5 : pluckerChunk 113 33 33 12 146 12 16 cML_w16ProjectionD9Device16_left rIL_w16ProjectionD9Device16_left 286 26 23 1239074 46131740 = (1239074, 46131740) := by decide +kernel
private theorem w16ProjectionD9Device16_left_6 : pluckerChunk 113 33 33 12 146 12 16 cML_w16ProjectionD9Device16_left rIL_w16ProjectionD9Device16_left 286 23 0 1239074 46131740 = (1239074, 46131740) := by decide +kernel
private theorem w16ProjectionD9Device16_left : pluckerUGFast 113 33 33 12 146 12 = (1239074, 46131740) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device16_left root_w16ProjectionD9Device16_left cm_w16ProjectionD9Device16_left rl_w16ProjectionD9Device16_left
  rw [show 33 + 146 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device16_left_0]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device16_left_1]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device16_left_2]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device16_left_3]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device16_left_4]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device16_left_5]
  exact w16ProjectionD9Device16_left_6
theorem w16ProjectionD9Device16_ok : proved 2601 2750 w16ProjectionD9Device16 := by
  change skewCheck 2601 2750 8500000 12 ⟨83,113,33,33,12,6,116⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device16_count w16ProjectionD9Device16_rank w16ProjectionD9Device16_left w16ProjectionD9Device16_right (by decide +kernel)

def w16ProjectionD9Device17 : Device := ⟨⟨74,101,30,30,10,5,127⟩, 8500000, 10⟩
private theorem w16ProjectionD9Device17_count : triStatsFast 101 30 30 10 = (20097, 1160236, 372020) := by decide +kernel
private theorem w16ProjectionD9Device17_rank_0 : triRankChunk 74 30 30 10 70 32 0 = 233559 := by decide +kernel
private theorem w16ProjectionD9Device17_rank_1 : triRankChunk 74 30 30 10 32 0 233559 = 439226 := by decide +kernel
private theorem w16ProjectionD9Device17_rank : triRankFastB 74 101 30 30 10 = 439226 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device17_rank_0]
  exact w16ProjectionD9Device17_rank_1
private def cML_w16ProjectionD9Device17_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 176, 186, 195, 203, 210, 216, 221, 225, 228, 230]
private def rIL_w16ProjectionD9Device17_right : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_w16ProjectionD9Device17_right : cFastB 30 30 10 131 30 30 = 231 := by decide +kernel
private theorem root_w16ProjectionD9Device17_right : Nat.sqrt 231 = 15 := by decide +kernel
private theorem cm_w16ProjectionD9Device17_right : buildCMid 30 30 10 131 (nmin (101 + 1) 30) 0 = cML_w16ProjectionD9Device17_right := by decide +kernel
private theorem rl_w16ProjectionD9Device17_right : buildRInf 5 231 200 1 = rIL_w16ProjectionD9Device17_right := by decide +kernel
private theorem w16ProjectionD9Device17_right_0 : pluckerChunk 101 30 30 10 131 5 15 cML_w16ProjectionD9Device17_right rIL_w16ProjectionD9Device17_right 231 26 135 0 0 = (145599, 1148809) := by decide +kernel
private theorem w16ProjectionD9Device17_right_1 : pluckerChunk 101 30 30 10 131 5 15 cML_w16ProjectionD9Device17_right rIL_w16ProjectionD9Device17_right 231 26 109 145599 1148809 = (556675, 8134402) := by decide +kernel
private theorem w16ProjectionD9Device17_right_2 : pluckerChunk 101 30 30 10 131 5 15 cML_w16ProjectionD9Device17_right rIL_w16ProjectionD9Device17_right 231 26 83 556675 8134402 = (825138, 19197506) := by decide +kernel
private theorem w16ProjectionD9Device17_right_3 : pluckerChunk 101 30 30 10 131 5 15 cML_w16ProjectionD9Device17_right rIL_w16ProjectionD9Device17_right 231 26 57 825138 19197506 = (937700, 26594902) := by decide +kernel
private theorem w16ProjectionD9Device17_right_4 : pluckerChunk 101 30 30 10 131 5 15 cML_w16ProjectionD9Device17_right rIL_w16ProjectionD9Device17_right 231 26 31 937700 26594902 = (944819, 27210952) := by decide +kernel
private theorem w16ProjectionD9Device17_right_5 : pluckerChunk 101 30 30 10 131 5 15 cML_w16ProjectionD9Device17_right rIL_w16ProjectionD9Device17_right 231 26 5 944819 27210952 = (944819, 27210952) := by decide +kernel
private theorem w16ProjectionD9Device17_right_6 : pluckerChunk 101 30 30 10 131 5 15 cML_w16ProjectionD9Device17_right rIL_w16ProjectionD9Device17_right 231 5 0 944819 27210952 = (944819, 27210952) := by decide +kernel
private theorem w16ProjectionD9Device17_right : pluckerUGFast 101 30 30 10 131 5 = (944819, 27210952) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device17_right root_w16ProjectionD9Device17_right cm_w16ProjectionD9Device17_right rl_w16ProjectionD9Device17_right
  rw [show 30 + 131 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device17_right_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device17_right_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device17_right_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device17_right_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device17_right_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device17_right_5]
  exact w16ProjectionD9Device17_right_6
private def cML_w16ProjectionD9Device17_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 176, 186, 195, 203, 210, 216, 221, 225, 228, 230]
private def rIL_w16ProjectionD9Device17_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215]
private theorem cMF_w16ProjectionD9Device17_left : cFastB 30 30 10 131 30 30 = 231 := by decide +kernel
private theorem root_w16ProjectionD9Device17_left : Nat.sqrt 231 = 15 := by decide +kernel
private theorem cm_w16ProjectionD9Device17_left : buildCMid 30 30 10 131 (nmin (101 + 1) 30) 0 = cML_w16ProjectionD9Device17_left := by decide +kernel
private theorem rl_w16ProjectionD9Device17_left : buildRInf 10 231 200 1 = rIL_w16ProjectionD9Device17_left := by decide +kernel
private theorem w16ProjectionD9Device17_left_0 : pluckerChunk 101 30 30 10 131 10 15 cML_w16ProjectionD9Device17_left rIL_w16ProjectionD9Device17_left 231 26 135 0 0 = (137019, 1766489) := by decide +kernel
private theorem w16ProjectionD9Device17_left_1 : pluckerChunk 101 30 30 10 131 10 15 cML_w16ProjectionD9Device17_left rIL_w16ProjectionD9Device17_left 231 26 109 137019 1766489 = (512156, 10383293) := by decide +kernel
private theorem w16ProjectionD9Device17_left_2 : pluckerChunk 101 30 30 10 131 10 15 cML_w16ProjectionD9Device17_left rIL_w16ProjectionD9Device17_left 231 26 83 512156 10383293 = (740423, 21308259) := by decide +kernel
private theorem w16ProjectionD9Device17_left_3 : pluckerChunk 101 30 30 10 131 10 15 cML_w16ProjectionD9Device17_left rIL_w16ProjectionD9Device17_left 231 26 57 740423 21308259 = (814318, 26601955) := by decide +kernel
private theorem w16ProjectionD9Device17_left_4 : pluckerChunk 101 30 30 10 131 10 15 cML_w16ProjectionD9Device17_left rIL_w16ProjectionD9Device17_left 231 26 31 814318 26601955 = (814934, 26659771) := by decide +kernel
private theorem w16ProjectionD9Device17_left_5 : pluckerChunk 101 30 30 10 131 10 15 cML_w16ProjectionD9Device17_left rIL_w16ProjectionD9Device17_left 231 26 5 814934 26659771 = (814934, 26659771) := by decide +kernel
private theorem w16ProjectionD9Device17_left_6 : pluckerChunk 101 30 30 10 131 10 15 cML_w16ProjectionD9Device17_left rIL_w16ProjectionD9Device17_left 231 5 0 814934 26659771 = (814934, 26659771) := by decide +kernel
private theorem w16ProjectionD9Device17_left : pluckerUGFast 101 30 30 10 131 10 = (814934, 26659771) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device17_left root_w16ProjectionD9Device17_left cm_w16ProjectionD9Device17_left rl_w16ProjectionD9Device17_left
  rw [show 30 + 131 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device17_left_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device17_left_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device17_left_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device17_left_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device17_left_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device17_left_5]
  exact w16ProjectionD9Device17_left_6
theorem w16ProjectionD9Device17_ok : proved 2601 2750 w16ProjectionD9Device17 := by
  change skewCheck 2601 2750 8500000 10 ⟨74,101,30,30,10,5,127⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device17_count w16ProjectionD9Device17_rank w16ProjectionD9Device17_left w16ProjectionD9Device17_right (by decide +kernel)

def w16ProjectionD9Device18 : Device := ⟨⟨67,92,26,26,9,3,114⟩, 8500000, 9⟩
private theorem w16ProjectionD9Device18_count : triStatsFast 92 26 26 9 = (14400, 752835, 232470) := by decide +kernel
private theorem w16ProjectionD9Device18_rank_0 : triRankChunk 67 26 26 9 70 23 0 = 192570 := by decide +kernel
private theorem w16ProjectionD9Device18_rank_1 : triRankChunk 67 26 26 9 23 0 192570 = 285270 := by decide +kernel
private theorem w16ProjectionD9Device18_rank : triRankFastB 67 92 26 26 9 = 285270 := by
  apply triRankFastB_of_chunk
  rw [show 92 + 1 = 70 + 23 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device18_rank_0]
  exact w16ProjectionD9Device18_rank_1
private def cML_w16ProjectionD9Device18_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w16ProjectionD9Device18_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178]
private theorem cMF_w16ProjectionD9Device18_right : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem root_w16ProjectionD9Device18_right : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w16ProjectionD9Device18_right : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_w16ProjectionD9Device18_right := by decide +kernel
private theorem rl_w16ProjectionD9Device18_right : buildRInf 3 180 200 1 = rIL_w16ProjectionD9Device18_right := by decide +kernel
private theorem w16ProjectionD9Device18_right_0 : pluckerChunk 92 26 26 9 118 3 13 cML_w16ProjectionD9Device18_right rIL_w16ProjectionD9Device18_right 180 26 118 0 0 = (131898, 785396) := by decide +kernel
private theorem w16ProjectionD9Device18_right_1 : pluckerChunk 92 26 26 9 118 3 13 cML_w16ProjectionD9Device18_right rIL_w16ProjectionD9Device18_right 180 26 92 131898 785396 = (424454, 5706117) := by decide +kernel
private theorem w16ProjectionD9Device18_right_2 : pluckerChunk 92 26 26 9 118 3 13 cML_w16ProjectionD9Device18_right rIL_w16ProjectionD9Device18_right 180 26 66 424454 5706117 = (597952, 12903697) := by decide +kernel
private theorem w16ProjectionD9Device18_right_3 : pluckerChunk 92 26 26 9 118 3 13 cML_w16ProjectionD9Device18_right rIL_w16ProjectionD9Device18_right 180 26 40 597952 12903697 = (652219, 16417399) := by decide +kernel
private theorem w16ProjectionD9Device18_right_4 : pluckerChunk 92 26 26 9 118 3 13 cML_w16ProjectionD9Device18_right rIL_w16ProjectionD9Device18_right 180 26 14 652219 16417399 = (652727, 16460773) := by decide +kernel
private theorem w16ProjectionD9Device18_right_5 : pluckerChunk 92 26 26 9 118 3 13 cML_w16ProjectionD9Device18_right rIL_w16ProjectionD9Device18_right 180 14 0 652727 16460773 = (652727, 16460773) := by decide +kernel
private theorem w16ProjectionD9Device18_right : pluckerUGFast 92 26 26 9 118 3 = (652727, 16460773) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device18_right root_w16ProjectionD9Device18_right cm_w16ProjectionD9Device18_right rl_w16ProjectionD9Device18_right
  rw [show 26 + 118 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device18_right_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device18_right_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device18_right_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device18_right_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device18_right_4]
  exact w16ProjectionD9Device18_right_5
private def cML_w16ProjectionD9Device18_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w16ProjectionD9Device18_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171]
private theorem cMF_w16ProjectionD9Device18_left : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem root_w16ProjectionD9Device18_left : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w16ProjectionD9Device18_left : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_w16ProjectionD9Device18_left := by decide +kernel
private theorem rl_w16ProjectionD9Device18_left : buildRInf 9 180 200 1 = rIL_w16ProjectionD9Device18_left := by decide +kernel
private theorem w16ProjectionD9Device18_left_0 : pluckerChunk 92 26 26 9 118 9 13 cML_w16ProjectionD9Device18_left rIL_w16ProjectionD9Device18_left 180 26 118 0 0 = (121725, 1455755) := by decide +kernel
private theorem w16ProjectionD9Device18_left_1 : pluckerChunk 92 26 26 9 118 9 13 cML_w16ProjectionD9Device18_left rIL_w16ProjectionD9Device18_left 180 26 92 121725 1455755 = (376998, 7738980) := by decide +kernel
private theorem w16ProjectionD9Device18_left_2 : pluckerChunk 92 26 26 9 118 9 13 cML_w16ProjectionD9Device18_left rIL_w16ProjectionD9Device18_left 180 26 66 376998 7738980 = (510690, 14397918) := by decide +kernel
private theorem w16ProjectionD9Device18_left_3 : pluckerChunk 92 26 26 9 118 9 13 cML_w16ProjectionD9Device18_left rIL_w16ProjectionD9Device18_left 180 26 40 510690 14397918 = (533868, 16051702) := by decide +kernel
private theorem w16ProjectionD9Device18_left_4 : pluckerChunk 92 26 26 9 118 9 13 cML_w16ProjectionD9Device18_left rIL_w16ProjectionD9Device18_left 180 26 14 533868 16051702 = (533868, 16051702) := by decide +kernel
private theorem w16ProjectionD9Device18_left_5 : pluckerChunk 92 26 26 9 118 9 13 cML_w16ProjectionD9Device18_left rIL_w16ProjectionD9Device18_left 180 14 0 533868 16051702 = (533868, 16051702) := by decide +kernel
private theorem w16ProjectionD9Device18_left : pluckerUGFast 92 26 26 9 118 9 = (533868, 16051702) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device18_left root_w16ProjectionD9Device18_left cm_w16ProjectionD9Device18_left rl_w16ProjectionD9Device18_left
  rw [show 26 + 118 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device18_left_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device18_left_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device18_left_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device18_left_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device18_left_4]
  exact w16ProjectionD9Device18_left_5
theorem w16ProjectionD9Device18_ok : proved 2601 2750 w16ProjectionD9Device18 := by
  change skewCheck 2601 2750 8500000 9 ⟨67,92,26,26,9,3,114⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device18_count w16ProjectionD9Device18_rank w16ProjectionD9Device18_left w16ProjectionD9Device18_right (by decide +kernel)

def w16ProjectionD9Device19 : Device := ⟨⟨62,85,24,24,8,2,112⟩, 8500000, 8⟩
private theorem w16ProjectionD9Device19_count : triStatsFast 85 24 24 8 = (11322, 546771, 167580) := by decide +kernel
private theorem w16ProjectionD9Device19_rank_0 : triRankChunk 62 24 24 8 70 16 0 = 170967 := by decide +kernel
private theorem w16ProjectionD9Device19_rank_1 : triRankChunk 62 24 24 8 16 0 170967 = 208305 := by decide +kernel
private theorem w16ProjectionD9Device19_rank : triRankFastB 62 85 24 24 8 = 208305 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device19_rank_0]
  exact w16ProjectionD9Device19_rank_1
private def cML_w16ProjectionD9Device19_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 125, 132, 138, 143, 147, 150, 152]
private def rIL_w16ProjectionD9Device19_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147]
private theorem cMF_w16ProjectionD9Device19_right : cFastB 24 24 8 109 24 24 = 153 := by decide +kernel
private theorem root_w16ProjectionD9Device19_right : Nat.sqrt 153 = 12 := by decide +kernel
private theorem cm_w16ProjectionD9Device19_right : buildCMid 24 24 8 109 (nmin (85 + 1) 24) 0 = cML_w16ProjectionD9Device19_right := by decide +kernel
private theorem rl_w16ProjectionD9Device19_right : buildRInf 2 153 200 1 = rIL_w16ProjectionD9Device19_right := by decide +kernel
private theorem w16ProjectionD9Device19_right_0 : pluckerChunk 85 24 24 8 109 2 12 cML_w16ProjectionD9Device19_right rIL_w16ProjectionD9Device19_right 153 26 107 0 0 = (118490, 600319) := by decide +kernel
private theorem w16ProjectionD9Device19_right_1 : pluckerChunk 85 24 24 8 109 2 12 cML_w16ProjectionD9Device19_right rIL_w16ProjectionD9Device19_right 153 26 81 118490 600319 = (342452, 4384838) := by decide +kernel
private theorem w16ProjectionD9Device19_right_2 : pluckerChunk 85 24 24 8 109 2 12 cML_w16ProjectionD9Device19_right rIL_w16ProjectionD9Device19_right 153 26 55 342452 4384838 = (464769, 9456983) := by decide +kernel
private theorem w16ProjectionD9Device19_right_3 : pluckerChunk 85 24 24 8 109 2 12 cML_w16ProjectionD9Device19_right rIL_w16ProjectionD9Device19_right 153 26 29 464769 9456983 = (490968, 11114380) := by decide +kernel
private theorem w16ProjectionD9Device19_right_4 : pluckerChunk 85 24 24 8 109 2 12 cML_w16ProjectionD9Device19_right rIL_w16ProjectionD9Device19_right 153 26 3 490968 11114380 = (490968, 11114380) := by decide +kernel
private theorem w16ProjectionD9Device19_right_5 : pluckerChunk 85 24 24 8 109 2 12 cML_w16ProjectionD9Device19_right rIL_w16ProjectionD9Device19_right 153 3 0 490968 11114380 = (490968, 11114380) := by decide +kernel
private theorem w16ProjectionD9Device19_right : pluckerUGFast 85 24 24 8 109 2 = (490968, 11114380) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device19_right root_w16ProjectionD9Device19_right cm_w16ProjectionD9Device19_right rl_w16ProjectionD9Device19_right
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device19_right_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device19_right_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device19_right_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device19_right_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device19_right_4]
  exact w16ProjectionD9Device19_right_5
private def cML_w16ProjectionD9Device19_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 125, 132, 138, 143, 147, 150, 152]
private def rIL_w16ProjectionD9Device19_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148]
private theorem cMF_w16ProjectionD9Device19_left : cFastB 24 24 8 109 24 24 = 153 := by decide +kernel
private theorem root_w16ProjectionD9Device19_left : Nat.sqrt 153 = 12 := by decide +kernel
private theorem cm_w16ProjectionD9Device19_left : buildCMid 24 24 8 109 (nmin (85 + 1) 24) 0 = cML_w16ProjectionD9Device19_left := by decide +kernel
private theorem rl_w16ProjectionD9Device19_left : buildRInf 8 153 200 1 = rIL_w16ProjectionD9Device19_left := by decide +kernel
private theorem w16ProjectionD9Device19_left_0 : pluckerChunk 85 24 24 8 109 8 12 cML_w16ProjectionD9Device19_left rIL_w16ProjectionD9Device19_left 153 26 107 0 0 = (108514, 1205941) := by decide +kernel
private theorem w16ProjectionD9Device19_left_1 : pluckerChunk 85 24 24 8 109 8 12 cML_w16ProjectionD9Device19_left rIL_w16ProjectionD9Device19_left 153 26 81 108514 1205941 = (298532, 6001671) := by decide +kernel
private theorem w16ProjectionD9Device19_left_2 : pluckerChunk 85 24 24 8 109 8 12 cML_w16ProjectionD9Device19_left rIL_w16ProjectionD9Device19_left 153 26 55 298532 6001671 = (385151, 10335592) := by decide +kernel
private theorem w16ProjectionD9Device19_left_3 : pluckerChunk 85 24 24 8 109 8 12 cML_w16ProjectionD9Device19_left rIL_w16ProjectionD9Device19_left 153 26 29 385151 10335592 = (392046, 10821735) := by decide +kernel
private theorem w16ProjectionD9Device19_left_4 : pluckerChunk 85 24 24 8 109 8 12 cML_w16ProjectionD9Device19_left rIL_w16ProjectionD9Device19_left 153 26 3 392046 10821735 = (392046, 10821735) := by decide +kernel
private theorem w16ProjectionD9Device19_left_5 : pluckerChunk 85 24 24 8 109 8 12 cML_w16ProjectionD9Device19_left rIL_w16ProjectionD9Device19_left 153 3 0 392046 10821735 = (392046, 10821735) := by decide +kernel
private theorem w16ProjectionD9Device19_left : pluckerUGFast 85 24 24 8 109 8 = (392046, 10821735) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device19_left root_w16ProjectionD9Device19_left cm_w16ProjectionD9Device19_left rl_w16ProjectionD9Device19_left
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device19_left_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device19_left_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device19_left_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device19_left_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device19_left_4]
  exact w16ProjectionD9Device19_left_5
theorem w16ProjectionD9Device19_ok : proved 2601 2750 w16ProjectionD9Device19 := by
  change skewCheck 2601 2750 8500000 8 ⟨62,85,24,24,8,2,112⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device19_count w16ProjectionD9Device19_rank w16ProjectionD9Device19_left w16ProjectionD9Device19_right (by decide +kernel)

def w16ProjectionD9Device20 : Device := ⟨⟨57,78,22,22,8,2,135⟩, 8500000, 8⟩
private theorem w16ProjectionD9Device20_count : triStatsFast 78 22 22 8 = (9180, 406800, 126120) := by decide +kernel
private theorem w16ProjectionD9Device20_rank_0 : triRankChunk 57 22 22 8 70 9 0 = 147330 := by decide +kernel
private theorem w16ProjectionD9Device20_rank_1 : triRankChunk 57 22 22 8 9 0 147330 = 155745 := by decide +kernel
private theorem w16ProjectionD9Device20_rank : triRankFastB 57 78 22 22 8 = 155745 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device20_rank_0]
  exact w16ProjectionD9Device20_rank_1
private def cML_w16ProjectionD9Device20_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_w16ProjectionD9Device20_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_w16ProjectionD9Device20_right : cFastB 22 22 8 100 22 22 = 135 := by decide +kernel
private theorem root_w16ProjectionD9Device20_right : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device20_right : buildCMid 22 22 8 100 (nmin (78 + 1) 22) 0 = cML_w16ProjectionD9Device20_right := by decide +kernel
private theorem rl_w16ProjectionD9Device20_right : buildRInf 2 135 200 1 = rIL_w16ProjectionD9Device20_right := by decide +kernel
private theorem w16ProjectionD9Device20_right_0 : pluckerChunk 78 22 22 8 100 2 11 cML_w16ProjectionD9Device20_right rIL_w16ProjectionD9Device20_right 135 26 96 0 0 = (104258, 541262) := by decide +kernel
private theorem w16ProjectionD9Device20_right_1 : pluckerChunk 78 22 22 8 100 2 11 cML_w16ProjectionD9Device20_right rIL_w16ProjectionD9Device20_right 135 26 70 104258 541262 = (274846, 3672544) := by decide +kernel
private theorem w16ProjectionD9Device20_right_2 : pluckerChunk 78 22 22 8 100 2 11 cML_w16ProjectionD9Device20_right rIL_w16ProjectionD9Device20_right 135 26 44 274846 3672544 = (354888, 7095047) := by decide +kernel
private theorem w16ProjectionD9Device20_right_3 : pluckerChunk 78 22 22 8 100 2 11 cML_w16ProjectionD9Device20_right rIL_w16ProjectionD9Device20_right 135 26 18 354888 7095047 = (362964, 7602700) := by decide +kernel
private theorem w16ProjectionD9Device20_right_4 : pluckerChunk 78 22 22 8 100 2 11 cML_w16ProjectionD9Device20_right rIL_w16ProjectionD9Device20_right 135 18 0 362964 7602700 = (362964, 7602700) := by decide +kernel
private theorem w16ProjectionD9Device20_right : pluckerUGFast 78 22 22 8 100 2 = (362964, 7602700) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device20_right root_w16ProjectionD9Device20_right cm_w16ProjectionD9Device20_right rl_w16ProjectionD9Device20_right
  rw [show 22 + 100 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device20_right_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device20_right_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device20_right_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device20_right_3]
  exact w16ProjectionD9Device20_right_4
private def cML_w16ProjectionD9Device20_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_w16ProjectionD9Device20_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132]
private theorem cMF_w16ProjectionD9Device20_left : cFastB 22 22 8 100 22 22 = 135 := by decide +kernel
private theorem root_w16ProjectionD9Device20_left : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device20_left : buildCMid 22 22 8 100 (nmin (78 + 1) 22) 0 = cML_w16ProjectionD9Device20_left := by decide +kernel
private theorem rl_w16ProjectionD9Device20_left : buildRInf 8 135 200 1 = rIL_w16ProjectionD9Device20_left := by decide +kernel
private theorem w16ProjectionD9Device20_left_0 : pluckerChunk 78 22 22 8 100 8 11 cML_w16ProjectionD9Device20_left rIL_w16ProjectionD9Device20_left 135 26 96 0 0 = (94329, 1071935) := by decide +kernel
private theorem w16ProjectionD9Device20_left_1 : pluckerChunk 78 22 22 8 100 8 11 cML_w16ProjectionD9Device20_left rIL_w16ProjectionD9Device20_left 135 26 70 94329 1071935 = (235105, 4825272) := by decide +kernel
private theorem w16ProjectionD9Device20_left_2 : pluckerChunk 78 22 22 8 100 8 11 cML_w16ProjectionD9Device20_left rIL_w16ProjectionD9Device20_left 135 26 44 235105 4825272 = (284878, 7336351) := by decide +kernel
private theorem w16ProjectionD9Device20_left_3 : pluckerChunk 78 22 22 8 100 8 11 cML_w16ProjectionD9Device20_left rIL_w16ProjectionD9Device20_left 135 26 18 284878 7336351 = (285455, 7377372) := by decide +kernel
private theorem w16ProjectionD9Device20_left_4 : pluckerChunk 78 22 22 8 100 8 11 cML_w16ProjectionD9Device20_left rIL_w16ProjectionD9Device20_left 135 18 0 285455 7377372 = (285455, 7377372) := by decide +kernel
private theorem w16ProjectionD9Device20_left : pluckerUGFast 78 22 22 8 100 8 = (285455, 7377372) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device20_left root_w16ProjectionD9Device20_left cm_w16ProjectionD9Device20_left rl_w16ProjectionD9Device20_left
  rw [show 22 + 100 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device20_left_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device20_left_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device20_left_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device20_left_3]
  exact w16ProjectionD9Device20_left_4
theorem w16ProjectionD9Device20_ok : proved 2601 2750 w16ProjectionD9Device20 := by
  change skewCheck 2601 2750 8500000 8 ⟨57,78,22,22,8,2,135⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device20_count w16ProjectionD9Device20_rank w16ProjectionD9Device20_left w16ProjectionD9Device20_right (by decide +kernel)

def w16ProjectionD9Device21 : Device := ⟨⟨56,77,22,22,7,2,159⟩, 8500000, 7⟩
private theorem w16ProjectionD9Device21_count : triStatsFast 77 22 22 7 = (8576, 375648, 115332) := by decide +kernel
private theorem w16ProjectionD9Device21_rank_0 : triRankChunk 56 22 22 7 70 8 0 = 135878 := by decide +kernel
private theorem w16ProjectionD9Device21_rank_1 : triRankChunk 56 22 22 7 8 0 135878 = 141968 := by decide +kernel
private theorem w16ProjectionD9Device21_rank : triRankFastB 56 77 22 22 7 = 141968 := by
  apply triRankFastB_of_chunk
  rw [show 77 + 1 = 70 + 8 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device21_rank_0]
  exact w16ProjectionD9Device21_rank_1
private def cML_w16ProjectionD9Device21_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 107, 113, 118, 122, 125, 127]
private def rIL_w16ProjectionD9Device21_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_w16ProjectionD9Device21_right : cFastB 22 22 7 99 22 22 = 128 := by decide +kernel
private theorem root_w16ProjectionD9Device21_right : Nat.sqrt 128 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device21_right : buildCMid 22 22 7 99 (nmin (77 + 1) 22) 0 = cML_w16ProjectionD9Device21_right := by decide +kernel
private theorem rl_w16ProjectionD9Device21_right : buildRInf 2 128 200 1 = rIL_w16ProjectionD9Device21_right := by decide +kernel
private theorem w16ProjectionD9Device21_right_0 : pluckerChunk 77 22 22 7 99 2 11 cML_w16ProjectionD9Device21_right rIL_w16ProjectionD9Device21_right 128 26 95 0 0 = (99398, 528666) := by decide +kernel
private theorem w16ProjectionD9Device21_right_1 : pluckerChunk 77 22 22 7 99 2 11 cML_w16ProjectionD9Device21_right rIL_w16ProjectionD9Device21_right 128 26 69 99398 528666 = (256647, 3468545) := by decide +kernel
private theorem w16ProjectionD9Device21_right_2 : pluckerChunk 77 22 22 7 99 2 11 cML_w16ProjectionD9Device21_right rIL_w16ProjectionD9Device21_right 128 26 43 256647 3468545 = (327996, 6538784) := by decide +kernel
private theorem w16ProjectionD9Device21_right_3 : pluckerChunk 77 22 22 7 99 2 11 cML_w16ProjectionD9Device21_right rIL_w16ProjectionD9Device21_right 128 26 17 327996 6538784 = (333972, 6915631) := by decide +kernel
private theorem w16ProjectionD9Device21_right_4 : pluckerChunk 77 22 22 7 99 2 11 cML_w16ProjectionD9Device21_right rIL_w16ProjectionD9Device21_right 128 17 0 333972 6915631 = (333972, 6915631) := by decide +kernel
private theorem w16ProjectionD9Device21_right : pluckerUGFast 77 22 22 7 99 2 = (333972, 6915631) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device21_right root_w16ProjectionD9Device21_right cm_w16ProjectionD9Device21_right rl_w16ProjectionD9Device21_right
  rw [show 22 + 99 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device21_right_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device21_right_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device21_right_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device21_right_3]
  exact w16ProjectionD9Device21_right_4
private def cML_w16ProjectionD9Device21_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 107, 113, 118, 122, 125, 127]
private def rIL_w16ProjectionD9Device21_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem cMF_w16ProjectionD9Device21_left : cFastB 22 22 7 99 22 22 = 128 := by decide +kernel
private theorem root_w16ProjectionD9Device21_left : Nat.sqrt 128 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device21_left : buildCMid 22 22 7 99 (nmin (77 + 1) 22) 0 = cML_w16ProjectionD9Device21_left := by decide +kernel
private theorem rl_w16ProjectionD9Device21_left : buildRInf 7 128 200 1 = rIL_w16ProjectionD9Device21_left := by decide +kernel
private theorem w16ProjectionD9Device21_left_0 : pluckerChunk 77 22 22 7 99 7 11 cML_w16ProjectionD9Device21_left rIL_w16ProjectionD9Device21_left 128 26 95 0 0 = (91366, 956354) := by decide +kernel
private theorem w16ProjectionD9Device21_left_1 : pluckerChunk 77 22 22 7 99 7 11 cML_w16ProjectionD9Device21_left rIL_w16ProjectionD9Device21_left 128 26 69 91366 956354 = (224404, 4389225) := by decide +kernel
private theorem w16ProjectionD9Device21_left_2 : pluckerChunk 77 22 22 7 99 7 11 cML_w16ProjectionD9Device21_left rIL_w16ProjectionD9Device21_left 128 26 43 224404 4389225 = (271174, 6708517) := by decide +kernel
private theorem w16ProjectionD9Device21_left_3 : pluckerChunk 77 22 22 7 99 7 11 cML_w16ProjectionD9Device21_left rIL_w16ProjectionD9Device21_left 128 26 17 271174 6708517 = (271695, 6745155) := by decide +kernel
private theorem w16ProjectionD9Device21_left_4 : pluckerChunk 77 22 22 7 99 7 11 cML_w16ProjectionD9Device21_left rIL_w16ProjectionD9Device21_left 128 17 0 271695 6745155 = (271695, 6745155) := by decide +kernel
private theorem w16ProjectionD9Device21_left : pluckerUGFast 77 22 22 7 99 7 = (271695, 6745155) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device21_left root_w16ProjectionD9Device21_left cm_w16ProjectionD9Device21_left rl_w16ProjectionD9Device21_left
  rw [show 22 + 99 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device21_left_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device21_left_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device21_left_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device21_left_3]
  exact w16ProjectionD9Device21_left_4
theorem w16ProjectionD9Device21_ok : proved 2601 2750 w16ProjectionD9Device21 := by
  change skewCheck 2601 2750 8500000 7 ⟨56,77,22,22,7,2,159⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device21_count w16ProjectionD9Device21_rank w16ProjectionD9Device21_left w16ProjectionD9Device21_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD9Device22 : Device := ⟨⟨81,111,32,32,11,14,407⟩, 8500000, 11⟩
private theorem w16ProjectionD9Device22_count : triStatsFast 111 32 32 11 = (25344, 1602458, 503668) := by decide +kernel
private theorem w16ProjectionD9Device22_rank_0 : triRankChunk 81 32 32 11 70 42 0 = 238039 := by decide +kernel
private theorem w16ProjectionD9Device22_rank_1 : triRankChunk 81 32 32 11 42 0 238039 = 605285 := by decide +kernel
private theorem w16ProjectionD9Device22_rank : triRankFastB 81 111 32 32 11 = 605285 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device22_rank_0]
  exact w16ProjectionD9Device22_rank_1
private def cML_w16ProjectionD9Device22_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_w16ProjectionD9Device22_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261]
private theorem cMF_w16ProjectionD9Device22_right : cFastB 32 32 11 143 32 32 = 264 := by decide +kernel
private theorem root_w16ProjectionD9Device22_right : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_w16ProjectionD9Device22_right : buildCMid 32 32 11 143 (nmin (111 + 1) 32) 0 = cML_w16ProjectionD9Device22_right := by decide +kernel
private theorem rl_w16ProjectionD9Device22_right : buildRInf 14 264 200 1 = rIL_w16ProjectionD9Device22_right := by decide +kernel
private theorem w16ProjectionD9Device22_right_0 : pluckerChunk 111 32 32 11 143 14 16 cML_w16ProjectionD9Device22_right rIL_w16ProjectionD9Device22_right 264 26 149 0 0 = (148203, 2498272) := by decide +kernel
private theorem w16ProjectionD9Device22_right_1 : pluckerChunk 111 32 32 11 143 14 16 cML_w16ProjectionD9Device22_right rIL_w16ProjectionD9Device22_right 264 26 123 148203 2498272 = (610610, 14502538) := by decide +kernel
private theorem w16ProjectionD9Device22_right_2 : pluckerChunk 111 32 32 11 143 14 16 cML_w16ProjectionD9Device22_right rIL_w16ProjectionD9Device22_right 264 26 97 610610 14502538 = (916396, 29958810) := by decide +kernel
private theorem w16ProjectionD9Device22_right_3 : pluckerChunk 111 32 32 11 143 14 16 cML_w16ProjectionD9Device22_right rIL_w16ProjectionD9Device22_right 264 26 71 916396 29958810 = (1043868, 39555100) := by decide +kernel
private theorem w16ProjectionD9Device22_right_4 : pluckerChunk 111 32 32 11 143 14 16 cML_w16ProjectionD9Device22_right rIL_w16ProjectionD9Device22_right 264 26 45 1043868 39555100 = (1050420, 40189182) := by decide +kernel
private theorem w16ProjectionD9Device22_right_5 : pluckerChunk 111 32 32 11 143 14 16 cML_w16ProjectionD9Device22_right rIL_w16ProjectionD9Device22_right 264 26 19 1050420 40189182 = (1050420, 40189182) := by decide +kernel
private theorem w16ProjectionD9Device22_right_6 : pluckerChunk 111 32 32 11 143 14 16 cML_w16ProjectionD9Device22_right rIL_w16ProjectionD9Device22_right 264 19 0 1050420 40189182 = (1050420, 40189182) := by decide +kernel
private theorem w16ProjectionD9Device22_right : pluckerUGFast 111 32 32 11 143 14 = (1050420, 40189182) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device22_right root_w16ProjectionD9Device22_right cm_w16ProjectionD9Device22_right rl_w16ProjectionD9Device22_right
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device22_right_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device22_right_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device22_right_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device22_right_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device22_right_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device22_right_5]
  exact w16ProjectionD9Device22_right_6
private def cML_w16ProjectionD9Device22_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_w16ProjectionD9Device22_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem cMF_w16ProjectionD9Device22_left : cFastB 32 32 11 143 32 32 = 264 := by decide +kernel
private theorem root_w16ProjectionD9Device22_left : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_w16ProjectionD9Device22_left : buildCMid 32 32 11 143 (nmin (111 + 1) 32) 0 = cML_w16ProjectionD9Device22_left := by decide +kernel
private theorem rl_w16ProjectionD9Device22_left : buildRInf 11 264 200 1 = rIL_w16ProjectionD9Device22_left := by decide +kernel
private theorem w16ProjectionD9Device22_left_0 : pluckerChunk 111 32 32 11 143 11 16 cML_w16ProjectionD9Device22_left rIL_w16ProjectionD9Device22_left 264 26 149 0 0 = (153381, 2125246) := by decide +kernel
private theorem w16ProjectionD9Device22_left_1 : pluckerChunk 111 32 32 11 143 11 16 cML_w16ProjectionD9Device22_left rIL_w16ProjectionD9Device22_left 264 26 123 153381 2125246 = (636729, 13153888) := by decide +kernel
private theorem w16ProjectionD9Device22_left_2 : pluckerChunk 111 32 32 11 143 11 16 cML_w16ProjectionD9Device22_left rIL_w16ProjectionD9Device22_left 264 26 97 636729 13153888 = (964771, 28683402) := by decide +kernel
private theorem w16ProjectionD9Device22_left_3 : pluckerChunk 111 32 32 11 143 11 16 cML_w16ProjectionD9Device22_left rIL_w16ProjectionD9Device22_left 264 26 71 964771 28683402 = (1114365, 39499632) := by decide +kernel
private theorem w16ProjectionD9Device22_left_4 : pluckerChunk 111 32 32 11 143 11 16 cML_w16ProjectionD9Device22_left rIL_w16ProjectionD9Device22_left 264 26 45 1114365 39499632 = (1127483, 40729140) := by decide +kernel
private theorem w16ProjectionD9Device22_left_5 : pluckerChunk 111 32 32 11 143 11 16 cML_w16ProjectionD9Device22_left rIL_w16ProjectionD9Device22_left 264 26 19 1127483 40729140 = (1127483, 40729140) := by decide +kernel
private theorem w16ProjectionD9Device22_left_6 : pluckerChunk 111 32 32 11 143 11 16 cML_w16ProjectionD9Device22_left rIL_w16ProjectionD9Device22_left 264 19 0 1127483 40729140 = (1127483, 40729140) := by decide +kernel
private theorem w16ProjectionD9Device22_left : pluckerUGFast 111 32 32 11 143 11 = (1127483, 40729140) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device22_left root_w16ProjectionD9Device22_left cm_w16ProjectionD9Device22_left rl_w16ProjectionD9Device22_left
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device22_left_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device22_left_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device22_left_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device22_left_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device22_left_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device22_left_5]
  exact w16ProjectionD9Device22_left_6
theorem w16ProjectionD9Device22_ok : proved 2601 2750 w16ProjectionD9Device22 := by
  change skewCheck 2601 2750 8500000 11 ⟨81,111,32,32,11,14,407⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device22_count w16ProjectionD9Device22_rank w16ProjectionD9Device22_left w16ProjectionD9Device22_right (by decide +kernel)

def w16ProjectionD9Device23 : Device := ⟨⟨81,111,32,32,13,22,409⟩, 239, 3⟩
private theorem w16ProjectionD9Device23_count : triStatsFast 111 32 32 13 = (26880, 1699950, 547260) := by decide +kernel
private theorem w16ProjectionD9Device23_rank_0 : triRankChunk 81 32 32 13 70 42 0 = 252034 := by decide +kernel
private theorem w16ProjectionD9Device23_rank_1 : triRankChunk 81 32 32 13 42 0 252034 = 641164 := by decide +kernel
private theorem w16ProjectionD9Device23_rank : triRankFastB 81 111 32 32 13 = 641164 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device23_rank_0]
  exact w16ProjectionD9Device23_rank_1
private def cML_w16ProjectionD9Device23_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w16ProjectionD9Device23_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_w16ProjectionD9Device23_right : cFastB 32 32 13 143 32 32 = 280 := by decide +kernel
private theorem root_w16ProjectionD9Device23_right : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w16ProjectionD9Device23_right : buildCMid 32 32 13 143 (nmin (111 + 1) 32) 0 = cML_w16ProjectionD9Device23_right := by decide +kernel
private theorem rl_w16ProjectionD9Device23_right : buildRInf 22 280 200 1 = rIL_w16ProjectionD9Device23_right := by decide +kernel
private theorem w16ProjectionD9Device23_right_0 : pluckerChunk 111 32 32 13 143 22 16 cML_w16ProjectionD9Device23_right rIL_w16ProjectionD9Device23_right 280 26 149 0 0 = (134638, 3345726) := by decide +kernel
private theorem w16ProjectionD9Device23_right_1 : pluckerChunk 111 32 32 13 143 22 16 cML_w16ProjectionD9Device23_right rIL_w16ProjectionD9Device23_right 280 26 123 134638 3345726 = (569300, 17946174) := by decide +kernel
private theorem w16ProjectionD9Device23_right_2 : pluckerChunk 111 32 32 13 143 22 16 cML_w16ProjectionD9Device23_right rIL_w16ProjectionD9Device23_right 280 26 97 569300 17946174 = (837750, 33511984) := by decide +kernel
private theorem w16ProjectionD9Device23_right_3 : pluckerChunk 111 32 32 13 143 22 16 cML_w16ProjectionD9Device23_right rIL_w16ProjectionD9Device23_right 280 26 71 837750 33511984 = (920084, 40232862) := by decide +kernel
private theorem w16ProjectionD9Device23_right_4 : pluckerChunk 111 32 32 13 143 22 16 cML_w16ProjectionD9Device23_right rIL_w16ProjectionD9Device23_right 280 26 45 920084 40232862 = (920445, 40270701) := by decide +kernel
private theorem w16ProjectionD9Device23_right_5 : pluckerChunk 111 32 32 13 143 22 16 cML_w16ProjectionD9Device23_right rIL_w16ProjectionD9Device23_right 280 26 19 920445 40270701 = (920445, 40270701) := by decide +kernel
private theorem w16ProjectionD9Device23_right_6 : pluckerChunk 111 32 32 13 143 22 16 cML_w16ProjectionD9Device23_right rIL_w16ProjectionD9Device23_right 280 19 0 920445 40270701 = (920445, 40270701) := by decide +kernel
private theorem w16ProjectionD9Device23_right : pluckerUGFast 111 32 32 13 143 22 = (920445, 40270701) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device23_right root_w16ProjectionD9Device23_right cm_w16ProjectionD9Device23_right rl_w16ProjectionD9Device23_right
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device23_right_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device23_right_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device23_right_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device23_right_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device23_right_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device23_right_5]
  exact w16ProjectionD9Device23_right_6
private def cML_w16ProjectionD9Device23_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w16ProjectionD9Device23_left : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271]
private theorem cMF_w16ProjectionD9Device23_left : cFastB 32 32 13 143 32 32 = 280 := by decide +kernel
private theorem root_w16ProjectionD9Device23_left : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w16ProjectionD9Device23_left : buildCMid 32 32 13 143 (nmin (111 + 1) 32) 0 = cML_w16ProjectionD9Device23_left := by decide +kernel
private theorem rl_w16ProjectionD9Device23_left : buildRInf 3 280 200 1 = rIL_w16ProjectionD9Device23_left := by decide +kernel
private theorem w16ProjectionD9Device23_left_0 : pluckerChunk 111 32 32 13 143 3 16 cML_w16ProjectionD9Device23_left rIL_w16ProjectionD9Device23_left 280 26 149 0 0 = (167489, 978592) := by decide +kernel
private theorem w16ProjectionD9Device23_left_1 : pluckerChunk 111 32 32 13 143 3 16 cML_w16ProjectionD9Device23_left rIL_w16ProjectionD9Device23_left 280 26 123 167489 978592 = (750487, 8346028) := by decide +kernel
private theorem w16ProjectionD9Device23_left_2 : pluckerChunk 111 32 32 13 143 3 16 cML_w16ProjectionD9Device23_left rIL_w16ProjectionD9Device23_left 280 26 97 750487 8346028 = (1188286, 23635389) := by decide +kernel
private theorem w16ProjectionD9Device23_left_3 : pluckerChunk 111 32 32 13 143 3 16 cML_w16ProjectionD9Device23_left rIL_w16ProjectionD9Device23_left 280 26 71 1188286 23635389 = (1436820, 38598051) := by decide +kernel
private theorem w16ProjectionD9Device23_left_4 : pluckerChunk 111 32 32 13 143 3 16 cML_w16ProjectionD9Device23_left rIL_w16ProjectionD9Device23_left 280 26 45 1436820 38598051 = (1505870, 44339465) := by decide +kernel
private theorem w16ProjectionD9Device23_left_5 : pluckerChunk 111 32 32 13 143 3 16 cML_w16ProjectionD9Device23_left rIL_w16ProjectionD9Device23_left 280 26 19 1505870 44339465 = (1506334, 44387958) := by decide +kernel
private theorem w16ProjectionD9Device23_left_6 : pluckerChunk 111 32 32 13 143 3 16 cML_w16ProjectionD9Device23_left rIL_w16ProjectionD9Device23_left 280 19 0 1506334 44387958 = (1506334, 44387958) := by decide +kernel
private theorem w16ProjectionD9Device23_left : pluckerUGFast 111 32 32 13 143 3 = (1506334, 44387958) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device23_left root_w16ProjectionD9Device23_left cm_w16ProjectionD9Device23_left rl_w16ProjectionD9Device23_left
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device23_left_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device23_left_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device23_left_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device23_left_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device23_left_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device23_left_5]
  exact w16ProjectionD9Device23_left_6
theorem w16ProjectionD9Device23_ok : proved 2601 2750 w16ProjectionD9Device23 := by
  change skewCheck 2601 2750 239 3 ⟨81,111,32,32,13,22,409⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device23_count w16ProjectionD9Device23_rank w16ProjectionD9Device23_left w16ProjectionD9Device23_right (by decide +kernel)

def w16ProjectionD9Device24 : Device := ⟨⟨75,102,32,32,15,11,107⟩, 179, 2⟩
private theorem w16ProjectionD9Device24_count : triStatsFast 102 32 32 15 = (25056, 1471368, 515784) := by decide +kernel
private theorem w16ProjectionD9Device24_rank_0 : triRankChunk 75 32 32 15 70 33 0 = 294587 := by decide +kernel
private theorem w16ProjectionD9Device24_rank_1 : triRankChunk 75 32 32 15 33 0 294587 = 551219 := by decide +kernel
private theorem w16ProjectionD9Device24_rank : triRankFastB 75 102 32 32 15 = 551219 := by
  apply triRankFastB_of_chunk
  rw [show 102 + 1 = 70 + 33 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device24_rank_0]
  exact w16ProjectionD9Device24_rank_1
private def cML_w16ProjectionD9Device24_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 183, 197, 210, 222, 233, 243, 252, 260, 267, 273, 278, 282, 285, 287]
private def rIL_w16ProjectionD9Device24_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286]
private theorem cMF_w16ProjectionD9Device24_right : cFastB 32 32 15 134 32 32 = 288 := by decide +kernel
private theorem root_w16ProjectionD9Device24_right : Nat.sqrt 288 = 16 := by decide +kernel
private theorem cm_w16ProjectionD9Device24_right : buildCMid 32 32 15 134 (nmin (102 + 1) 32) 0 = cML_w16ProjectionD9Device24_right := by decide +kernel
private theorem rl_w16ProjectionD9Device24_right : buildRInf 11 288 200 1 = rIL_w16ProjectionD9Device24_right := by decide +kernel
private theorem w16ProjectionD9Device24_right_0 : pluckerChunk 102 32 32 15 134 11 16 cML_w16ProjectionD9Device24_right rIL_w16ProjectionD9Device24_right 288 26 140 0 0 = (138096, 1912476) := by decide +kernel
private theorem w16ProjectionD9Device24_right_1 : pluckerChunk 102 32 32 15 134 11 16 cML_w16ProjectionD9Device24_right rIL_w16ProjectionD9Device24_right 288 26 114 138096 1912476 = (600665, 12186760) := by decide +kernel
private theorem w16ProjectionD9Device24_right_2 : pluckerChunk 102 32 32 15 134 11 16 cML_w16ProjectionD9Device24_right rIL_w16ProjectionD9Device24_right 288 26 88 600665 12186760 = (895999, 25897028) := by decide +kernel
private theorem w16ProjectionD9Device24_right_3 : pluckerChunk 102 32 32 15 134 11 16 cML_w16ProjectionD9Device24_right rIL_w16ProjectionD9Device24_right 288 26 62 895999 25897028 = (998430, 33108503) := by decide +kernel
private theorem w16ProjectionD9Device24_right_4 : pluckerChunk 102 32 32 15 134 11 16 cML_w16ProjectionD9Device24_right rIL_w16ProjectionD9Device24_right 288 26 36 998430 33108503 = (1000270, 33277985) := by decide +kernel
private theorem w16ProjectionD9Device24_right_5 : pluckerChunk 102 32 32 15 134 11 16 cML_w16ProjectionD9Device24_right rIL_w16ProjectionD9Device24_right 288 26 10 1000270 33277985 = (1000270, 33277985) := by decide +kernel
private theorem w16ProjectionD9Device24_right_6 : pluckerChunk 102 32 32 15 134 11 16 cML_w16ProjectionD9Device24_right rIL_w16ProjectionD9Device24_right 288 10 0 1000270 33277985 = (1000270, 33277985) := by decide +kernel
private theorem w16ProjectionD9Device24_right : pluckerUGFast 102 32 32 15 134 11 = (1000270, 33277985) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device24_right root_w16ProjectionD9Device24_right cm_w16ProjectionD9Device24_right rl_w16ProjectionD9Device24_right
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device24_right_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device24_right_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device24_right_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device24_right_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device24_right_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device24_right_5]
  exact w16ProjectionD9Device24_right_6
private def cML_w16ProjectionD9Device24_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 183, 197, 210, 222, 233, 243, 252, 260, 267, 273, 278, 282, 285, 287]
private def rIL_w16ProjectionD9Device24_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280]
private theorem cMF_w16ProjectionD9Device24_left : cFastB 32 32 15 134 32 32 = 288 := by decide +kernel
private theorem root_w16ProjectionD9Device24_left : Nat.sqrt 288 = 16 := by decide +kernel
private theorem cm_w16ProjectionD9Device24_left : buildCMid 32 32 15 134 (nmin (102 + 1) 32) 0 = cML_w16ProjectionD9Device24_left := by decide +kernel
private theorem rl_w16ProjectionD9Device24_left : buildRInf 2 288 200 1 = rIL_w16ProjectionD9Device24_left := by decide +kernel
private theorem w16ProjectionD9Device24_left_0 : pluckerChunk 102 32 32 15 134 2 16 cML_w16ProjectionD9Device24_left rIL_w16ProjectionD9Device24_left 288 26 140 0 0 = (153657, 744519) := by decide +kernel
private theorem w16ProjectionD9Device24_left_1 : pluckerChunk 102 32 32 15 134 2 16 cML_w16ProjectionD9Device24_left rIL_w16ProjectionD9Device24_left 288 26 114 153657 744519 = (698563, 6728983) := by decide +kernel
private theorem w16ProjectionD9Device24_left_2 : pluckerChunk 102 32 32 15 134 2 16 cML_w16ProjectionD9Device24_left rIL_w16ProjectionD9Device24_left 288 26 88 698563 6728983 = (1099697, 19689132) := by decide +kernel
private theorem w16ProjectionD9Device24_left_3 : pluckerChunk 102 32 32 15 134 2 16 cML_w16ProjectionD9Device24_left rIL_w16ProjectionD9Device24_left 288 26 62 1099697 19689132 = (1306257, 31509624) := by decide +kernel
private theorem w16ProjectionD9Device24_left_4 : pluckerChunk 102 32 32 15 134 2 16 cML_w16ProjectionD9Device24_left rIL_w16ProjectionD9Device24_left 288 26 36 1306257 31509624 = (1344971, 34561954) := by decide +kernel
private theorem w16ProjectionD9Device24_left_5 : pluckerChunk 102 32 32 15 134 2 16 cML_w16ProjectionD9Device24_left rIL_w16ProjectionD9Device24_left 288 26 10 1344971 34561954 = (1344971, 34561954) := by decide +kernel
private theorem w16ProjectionD9Device24_left_6 : pluckerChunk 102 32 32 15 134 2 16 cML_w16ProjectionD9Device24_left rIL_w16ProjectionD9Device24_left 288 10 0 1344971 34561954 = (1344971, 34561954) := by decide +kernel
private theorem w16ProjectionD9Device24_left : pluckerUGFast 102 32 32 15 134 2 = (1344971, 34561954) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device24_left root_w16ProjectionD9Device24_left cm_w16ProjectionD9Device24_left rl_w16ProjectionD9Device24_left
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device24_left_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device24_left_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device24_left_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device24_left_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device24_left_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device24_left_5]
  exact w16ProjectionD9Device24_left_6
theorem w16ProjectionD9Device24_ok : proved 2601 2750 w16ProjectionD9Device24 := by
  change skewCheck 2601 2750 179 2 ⟨75,102,32,32,15,11,107⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device24_count w16ProjectionD9Device24_rank w16ProjectionD9Device24_left w16ProjectionD9Device24_right (by decide +kernel)

def w16ProjectionD9Device25 : Device := ⟨⟨60,82,25,25,10,5,95⟩, 179, 2⟩
private theorem w16ProjectionD9Device25_count : triStatsFast 82 25 25 10 = (12408, 583528, 196130) := by decide +kernel
private theorem w16ProjectionD9Device25_rank_0 : triRankChunk 60 25 25 10 70 13 0 = 195774 := by decide +kernel
private theorem w16ProjectionD9Device25_rank_1 : triRankChunk 60 25 25 10 13 0 195774 = 218786 := by decide +kernel
private theorem w16ProjectionD9Device25_rank : triRankFastB 60 82 25 25 10 = 218786 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device25_rank_0]
  exact w16ProjectionD9Device25_rank_1
private def cML_w16ProjectionD9Device25_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w16ProjectionD9Device25_right : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165]
private theorem cMF_w16ProjectionD9Device25_right : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_w16ProjectionD9Device25_right : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w16ProjectionD9Device25_right : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_w16ProjectionD9Device25_right := by decide +kernel
private theorem rl_w16ProjectionD9Device25_right : buildRInf 5 176 200 1 = rIL_w16ProjectionD9Device25_right := by decide +kernel
private theorem w16ProjectionD9Device25_right_0 : pluckerChunk 82 25 25 10 107 5 13 cML_w16ProjectionD9Device25_right rIL_w16ProjectionD9Device25_right 176 26 106 0 0 = (112995, 892632) := by decide +kernel
private theorem w16ProjectionD9Device25_right_1 : pluckerChunk 82 25 25 10 107 5 13 cML_w16ProjectionD9Device25_right rIL_w16ProjectionD9Device25_right 176 26 80 112995 892632 = (339108, 5441033) := by decide +kernel
private theorem w16ProjectionD9Device25_right_2 : pluckerChunk 82 25 25 10 107 5 13 cML_w16ProjectionD9Device25_right rIL_w16ProjectionD9Device25_right 176 26 54 339108 5441033 = (446956, 10265592) := by decide +kernel
private theorem w16ProjectionD9Device25_right_3 : pluckerChunk 82 25 25 10 107 5 13 cML_w16ProjectionD9Device25_right rIL_w16ProjectionD9Device25_right 176 26 28 446956 10265592 = (458704, 11032583) := by decide +kernel
private theorem w16ProjectionD9Device25_right_4 : pluckerChunk 82 25 25 10 107 5 13 cML_w16ProjectionD9Device25_right rIL_w16ProjectionD9Device25_right 176 26 2 458704 11032583 = (458704, 11032583) := by decide +kernel
private theorem w16ProjectionD9Device25_right_5 : pluckerChunk 82 25 25 10 107 5 13 cML_w16ProjectionD9Device25_right rIL_w16ProjectionD9Device25_right 176 2 0 458704 11032583 = (458704, 11032583) := by decide +kernel
private theorem w16ProjectionD9Device25_right : pluckerUGFast 82 25 25 10 107 5 = (458704, 11032583) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device25_right root_w16ProjectionD9Device25_right cm_w16ProjectionD9Device25_right rl_w16ProjectionD9Device25_right
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device25_right_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device25_right_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device25_right_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device25_right_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device25_right_4]
  exact w16ProjectionD9Device25_right_5
private def cML_w16ProjectionD9Device25_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w16ProjectionD9Device25_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem cMF_w16ProjectionD9Device25_left : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_w16ProjectionD9Device25_left : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w16ProjectionD9Device25_left : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_w16ProjectionD9Device25_left := by decide +kernel
private theorem rl_w16ProjectionD9Device25_left : buildRInf 2 176 200 1 = rIL_w16ProjectionD9Device25_left := by decide +kernel
private theorem w16ProjectionD9Device25_left_0 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device25_left rIL_w16ProjectionD9Device25_left 176 26 106 0 0 = (118155, 577864) := by decide +kernel
private theorem w16ProjectionD9Device25_left_1 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device25_left rIL_w16ProjectionD9Device25_left 176 26 80 118155 577864 = (366140, 4423998) := by decide +kernel
private theorem w16ProjectionD9Device25_left_2 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device25_left rIL_w16ProjectionD9Device25_left 176 26 54 366140 4423998 = (498246, 9663128) := by decide +kernel
private theorem w16ProjectionD9Device25_left_3 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device25_left rIL_w16ProjectionD9Device25_left 176 26 28 498246 9663128 = (523246, 11189361) := by decide +kernel
private theorem w16ProjectionD9Device25_left_4 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device25_left rIL_w16ProjectionD9Device25_left 176 26 2 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem w16ProjectionD9Device25_left_5 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device25_left rIL_w16ProjectionD9Device25_left 176 2 0 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem w16ProjectionD9Device25_left : pluckerUGFast 82 25 25 10 107 2 = (523246, 11189361) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device25_left root_w16ProjectionD9Device25_left cm_w16ProjectionD9Device25_left rl_w16ProjectionD9Device25_left
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device25_left_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device25_left_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device25_left_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device25_left_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device25_left_4]
  exact w16ProjectionD9Device25_left_5
theorem w16ProjectionD9Device25_ok : proved 2601 2750 w16ProjectionD9Device25 := by
  change skewCheck 2601 2750 179 2 ⟨60,82,25,25,10,5,95⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device25_count w16ProjectionD9Device25_rank w16ProjectionD9Device25_left w16ProjectionD9Device25_right (by decide +kernel)

def w16ProjectionD9Device26 : Device := ⟨⟨52,71,22,22,9,1,59⟩, 119, 1⟩
private theorem w16ProjectionD9Device26_count : triStatsFast 71 22 22 9 = (8540, 348425, 118875) := by decide +kernel
private theorem w16ProjectionD9Device26_rank_0 : triRankChunk 52 22 22 9 70 2 0 = 130391 := by decide +kernel
private theorem w16ProjectionD9Device26_rank_1 : triRankChunk 52 22 22 9 2 0 130391 = 130596 := by decide +kernel
private theorem w16ProjectionD9Device26_rank : triRankFastB 52 71 22 22 9 = 130596 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device26_rank_0]
  exact w16ProjectionD9Device26_rank_1
private def cML_w16ProjectionD9Device26_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_w16ProjectionD9Device26_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_w16ProjectionD9Device26_right : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem root_w16ProjectionD9Device26_right : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device26_right : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_w16ProjectionD9Device26_right := by decide +kernel
private theorem rl_w16ProjectionD9Device26_right : buildRInf 1 140 200 1 = rIL_w16ProjectionD9Device26_right := by decide +kernel
private theorem w16ProjectionD9Device26_right_0 : pluckerChunk 71 22 22 9 93 1 11 cML_w16ProjectionD9Device26_right rIL_w16ProjectionD9Device26_right 140 26 89 0 0 = (96571, 391940) := by decide +kernel
private theorem w16ProjectionD9Device26_right_1 : pluckerChunk 71 22 22 9 93 1 11 cML_w16ProjectionD9Device26_right rIL_w16ProjectionD9Device26_right 140 26 63 96571 391940 = (256208, 2948270) := by decide +kernel
private theorem w16ProjectionD9Device26_right_2 : pluckerChunk 71 22 22 9 93 1 11 cML_w16ProjectionD9Device26_right rIL_w16ProjectionD9Device26_right 140 26 37 256208 2948270 = (322824, 5586379) := by decide +kernel
private theorem w16ProjectionD9Device26_right_3 : pluckerChunk 71 22 22 9 93 1 11 cML_w16ProjectionD9Device26_right rIL_w16ProjectionD9Device26_right 140 26 11 322824 5586379 = (326533, 5805474) := by decide +kernel
private theorem w16ProjectionD9Device26_right_4 : pluckerChunk 71 22 22 9 93 1 11 cML_w16ProjectionD9Device26_right rIL_w16ProjectionD9Device26_right 140 11 0 326533 5805474 = (326533, 5805474) := by decide +kernel
private theorem w16ProjectionD9Device26_right : pluckerUGFast 71 22 22 9 93 1 = (326533, 5805474) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device26_right root_w16ProjectionD9Device26_right cm_w16ProjectionD9Device26_right rl_w16ProjectionD9Device26_right
  rw [show 22 + 93 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device26_right_0]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device26_right_1]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device26_right_2]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device26_right_3]
  exact w16ProjectionD9Device26_right_4
private def cML_w16ProjectionD9Device26_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_w16ProjectionD9Device26_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_w16ProjectionD9Device26_left : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem root_w16ProjectionD9Device26_left : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device26_left : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_w16ProjectionD9Device26_left := by decide +kernel
private theorem rl_w16ProjectionD9Device26_left : buildRInf 1 140 200 1 = rIL_w16ProjectionD9Device26_left := by decide +kernel
private theorem w16ProjectionD9Device26_left_0 : pluckerChunk 71 22 22 9 93 1 11 cML_w16ProjectionD9Device26_left rIL_w16ProjectionD9Device26_left 140 26 89 0 0 = (96571, 391940) := by decide +kernel
private theorem w16ProjectionD9Device26_left_1 : pluckerChunk 71 22 22 9 93 1 11 cML_w16ProjectionD9Device26_left rIL_w16ProjectionD9Device26_left 140 26 63 96571 391940 = (256208, 2948270) := by decide +kernel
private theorem w16ProjectionD9Device26_left_2 : pluckerChunk 71 22 22 9 93 1 11 cML_w16ProjectionD9Device26_left rIL_w16ProjectionD9Device26_left 140 26 37 256208 2948270 = (322824, 5586379) := by decide +kernel
private theorem w16ProjectionD9Device26_left_3 : pluckerChunk 71 22 22 9 93 1 11 cML_w16ProjectionD9Device26_left rIL_w16ProjectionD9Device26_left 140 26 11 322824 5586379 = (326533, 5805474) := by decide +kernel
private theorem w16ProjectionD9Device26_left_4 : pluckerChunk 71 22 22 9 93 1 11 cML_w16ProjectionD9Device26_left rIL_w16ProjectionD9Device26_left 140 11 0 326533 5805474 = (326533, 5805474) := by decide +kernel
private theorem w16ProjectionD9Device26_left : pluckerUGFast 71 22 22 9 93 1 = (326533, 5805474) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device26_left root_w16ProjectionD9Device26_left cm_w16ProjectionD9Device26_left rl_w16ProjectionD9Device26_left
  rw [show 22 + 93 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device26_left_0]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device26_left_1]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device26_left_2]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device26_left_3]
  exact w16ProjectionD9Device26_left_4
theorem w16ProjectionD9Device26_ok : proved 2601 2750 w16ProjectionD9Device26 := by
  change skewCheck 2601 2750 119 1 ⟨52,71,22,22,9,1,59⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device26_count w16ProjectionD9Device26_rank w16ProjectionD9Device26_left w16ProjectionD9Device26_right (by decide +kernel)

def w16ProjectionD9Device27 : Device := ⟨⟨60,82,25,25,10,2,62⟩, 179, 2⟩
private theorem w16ProjectionD9Device27_count : triStatsFast 82 25 25 10 = (12408, 583528, 196130) := by decide +kernel
private theorem w16ProjectionD9Device27_rank_0 : triRankChunk 60 25 25 10 70 13 0 = 195774 := by decide +kernel
private theorem w16ProjectionD9Device27_rank_1 : triRankChunk 60 25 25 10 13 0 195774 = 218786 := by decide +kernel
private theorem w16ProjectionD9Device27_rank : triRankFastB 60 82 25 25 10 = 218786 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device27_rank_0]
  exact w16ProjectionD9Device27_rank_1
private def cML_w16ProjectionD9Device27_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w16ProjectionD9Device27_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem cMF_w16ProjectionD9Device27_right : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_w16ProjectionD9Device27_right : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w16ProjectionD9Device27_right : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_w16ProjectionD9Device27_right := by decide +kernel
private theorem rl_w16ProjectionD9Device27_right : buildRInf 2 176 200 1 = rIL_w16ProjectionD9Device27_right := by decide +kernel
private theorem w16ProjectionD9Device27_right_0 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device27_right rIL_w16ProjectionD9Device27_right 176 26 106 0 0 = (118155, 577864) := by decide +kernel
private theorem w16ProjectionD9Device27_right_1 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device27_right rIL_w16ProjectionD9Device27_right 176 26 80 118155 577864 = (366140, 4423998) := by decide +kernel
private theorem w16ProjectionD9Device27_right_2 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device27_right rIL_w16ProjectionD9Device27_right 176 26 54 366140 4423998 = (498246, 9663128) := by decide +kernel
private theorem w16ProjectionD9Device27_right_3 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device27_right rIL_w16ProjectionD9Device27_right 176 26 28 498246 9663128 = (523246, 11189361) := by decide +kernel
private theorem w16ProjectionD9Device27_right_4 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device27_right rIL_w16ProjectionD9Device27_right 176 26 2 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem w16ProjectionD9Device27_right_5 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device27_right rIL_w16ProjectionD9Device27_right 176 2 0 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem w16ProjectionD9Device27_right : pluckerUGFast 82 25 25 10 107 2 = (523246, 11189361) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device27_right root_w16ProjectionD9Device27_right cm_w16ProjectionD9Device27_right rl_w16ProjectionD9Device27_right
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device27_right_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device27_right_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device27_right_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device27_right_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device27_right_4]
  exact w16ProjectionD9Device27_right_5
private def cML_w16ProjectionD9Device27_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w16ProjectionD9Device27_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem cMF_w16ProjectionD9Device27_left : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_w16ProjectionD9Device27_left : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w16ProjectionD9Device27_left : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_w16ProjectionD9Device27_left := by decide +kernel
private theorem rl_w16ProjectionD9Device27_left : buildRInf 2 176 200 1 = rIL_w16ProjectionD9Device27_left := by decide +kernel
private theorem w16ProjectionD9Device27_left_0 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device27_left rIL_w16ProjectionD9Device27_left 176 26 106 0 0 = (118155, 577864) := by decide +kernel
private theorem w16ProjectionD9Device27_left_1 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device27_left rIL_w16ProjectionD9Device27_left 176 26 80 118155 577864 = (366140, 4423998) := by decide +kernel
private theorem w16ProjectionD9Device27_left_2 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device27_left rIL_w16ProjectionD9Device27_left 176 26 54 366140 4423998 = (498246, 9663128) := by decide +kernel
private theorem w16ProjectionD9Device27_left_3 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device27_left rIL_w16ProjectionD9Device27_left 176 26 28 498246 9663128 = (523246, 11189361) := by decide +kernel
private theorem w16ProjectionD9Device27_left_4 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device27_left rIL_w16ProjectionD9Device27_left 176 26 2 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem w16ProjectionD9Device27_left_5 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device27_left rIL_w16ProjectionD9Device27_left 176 2 0 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem w16ProjectionD9Device27_left : pluckerUGFast 82 25 25 10 107 2 = (523246, 11189361) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device27_left root_w16ProjectionD9Device27_left cm_w16ProjectionD9Device27_left rl_w16ProjectionD9Device27_left
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device27_left_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device27_left_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device27_left_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device27_left_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device27_left_4]
  exact w16ProjectionD9Device27_left_5
theorem w16ProjectionD9Device27_ok : proved 2601 2750 w16ProjectionD9Device27 := by
  change skewCheck 2601 2750 179 2 ⟨60,82,25,25,10,2,62⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device27_count w16ProjectionD9Device27_rank w16ProjectionD9Device27_left w16ProjectionD9Device27_right (by decide +kernel)

def w16ProjectionD9Device28 : Device := ⟨⟨60,82,25,25,10,11,358⟩, 179, 2⟩
private theorem w16ProjectionD9Device28_count : triStatsFast 82 25 25 10 = (12408, 583528, 196130) := by decide +kernel
private theorem w16ProjectionD9Device28_rank_0 : triRankChunk 60 25 25 10 70 13 0 = 195774 := by decide +kernel
private theorem w16ProjectionD9Device28_rank_1 : triRankChunk 60 25 25 10 13 0 195774 = 218786 := by decide +kernel
private theorem w16ProjectionD9Device28_rank : triRankFastB 60 82 25 25 10 = 218786 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device28_rank_0]
  exact w16ProjectionD9Device28_rank_1
private def cML_w16ProjectionD9Device28_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w16ProjectionD9Device28_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163]
private theorem cMF_w16ProjectionD9Device28_right : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_w16ProjectionD9Device28_right : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w16ProjectionD9Device28_right : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_w16ProjectionD9Device28_right := by decide +kernel
private theorem rl_w16ProjectionD9Device28_right : buildRInf 11 176 200 1 = rIL_w16ProjectionD9Device28_right := by decide +kernel
private theorem w16ProjectionD9Device28_right_0 : pluckerChunk 82 25 25 10 107 11 13 cML_w16ProjectionD9Device28_right rIL_w16ProjectionD9Device28_right 176 26 106 0 0 = (102699, 1427928) := by decide +kernel
private theorem w16ProjectionD9Device28_right_1 : pluckerChunk 82 25 25 10 107 11 13 cML_w16ProjectionD9Device28_right rIL_w16ProjectionD9Device28_right 176 26 80 102699 1427928 = (296086, 6671313) := by decide +kernel
private theorem w16ProjectionD9Device28_right_2 : pluckerChunk 82 25 25 10 107 11 13 cML_w16ProjectionD9Device28_right rIL_w16ProjectionD9Device28_right 176 26 54 296086 6671313 = (370648, 10498808) := by decide +kernel
private theorem w16ProjectionD9Device28_right_3 : pluckerChunk 82 25 25 10 107 11 13 cML_w16ProjectionD9Device28_right rIL_w16ProjectionD9Device28_right 176 26 28 370648 10498808 = (372617, 10640521) := by decide +kernel
private theorem w16ProjectionD9Device28_right_4 : pluckerChunk 82 25 25 10 107 11 13 cML_w16ProjectionD9Device28_right rIL_w16ProjectionD9Device28_right 176 26 2 372617 10640521 = (372617, 10640521) := by decide +kernel
private theorem w16ProjectionD9Device28_right_5 : pluckerChunk 82 25 25 10 107 11 13 cML_w16ProjectionD9Device28_right rIL_w16ProjectionD9Device28_right 176 2 0 372617 10640521 = (372617, 10640521) := by decide +kernel
private theorem w16ProjectionD9Device28_right : pluckerUGFast 82 25 25 10 107 11 = (372617, 10640521) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device28_right root_w16ProjectionD9Device28_right cm_w16ProjectionD9Device28_right rl_w16ProjectionD9Device28_right
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device28_right_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device28_right_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device28_right_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device28_right_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device28_right_4]
  exact w16ProjectionD9Device28_right_5
private def cML_w16ProjectionD9Device28_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w16ProjectionD9Device28_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem cMF_w16ProjectionD9Device28_left : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_w16ProjectionD9Device28_left : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w16ProjectionD9Device28_left : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_w16ProjectionD9Device28_left := by decide +kernel
private theorem rl_w16ProjectionD9Device28_left : buildRInf 2 176 200 1 = rIL_w16ProjectionD9Device28_left := by decide +kernel
private theorem w16ProjectionD9Device28_left_0 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device28_left rIL_w16ProjectionD9Device28_left 176 26 106 0 0 = (118155, 577864) := by decide +kernel
private theorem w16ProjectionD9Device28_left_1 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device28_left rIL_w16ProjectionD9Device28_left 176 26 80 118155 577864 = (366140, 4423998) := by decide +kernel
private theorem w16ProjectionD9Device28_left_2 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device28_left rIL_w16ProjectionD9Device28_left 176 26 54 366140 4423998 = (498246, 9663128) := by decide +kernel
private theorem w16ProjectionD9Device28_left_3 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device28_left rIL_w16ProjectionD9Device28_left 176 26 28 498246 9663128 = (523246, 11189361) := by decide +kernel
private theorem w16ProjectionD9Device28_left_4 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device28_left rIL_w16ProjectionD9Device28_left 176 26 2 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem w16ProjectionD9Device28_left_5 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device28_left rIL_w16ProjectionD9Device28_left 176 2 0 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem w16ProjectionD9Device28_left : pluckerUGFast 82 25 25 10 107 2 = (523246, 11189361) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device28_left root_w16ProjectionD9Device28_left cm_w16ProjectionD9Device28_left rl_w16ProjectionD9Device28_left
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device28_left_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device28_left_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device28_left_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device28_left_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device28_left_4]
  exact w16ProjectionD9Device28_left_5
theorem w16ProjectionD9Device28_ok : proved 2601 2750 w16ProjectionD9Device28 := by
  change skewCheck 2601 2750 179 2 ⟨60,82,25,25,10,11,358⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device28_count w16ProjectionD9Device28_rank w16ProjectionD9Device28_left w16ProjectionD9Device28_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD9Device29 : Device := ⟨⟨60,82,25,25,10,8,158⟩, 179, 2⟩
private theorem w16ProjectionD9Device29_count : triStatsFast 82 25 25 10 = (12408, 583528, 196130) := by decide +kernel
private theorem w16ProjectionD9Device29_rank_0 : triRankChunk 60 25 25 10 70 13 0 = 195774 := by decide +kernel
private theorem w16ProjectionD9Device29_rank_1 : triRankChunk 60 25 25 10 13 0 195774 = 218786 := by decide +kernel
private theorem w16ProjectionD9Device29_rank : triRankFastB 60 82 25 25 10 = 218786 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device29_rank_0]
  exact w16ProjectionD9Device29_rank_1
private def cML_w16ProjectionD9Device29_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w16ProjectionD9Device29_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_w16ProjectionD9Device29_right : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_w16ProjectionD9Device29_right : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w16ProjectionD9Device29_right : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_w16ProjectionD9Device29_right := by decide +kernel
private theorem rl_w16ProjectionD9Device29_right : buildRInf 8 176 200 1 = rIL_w16ProjectionD9Device29_right := by decide +kernel
private theorem w16ProjectionD9Device29_right_0 : pluckerChunk 82 25 25 10 107 8 13 cML_w16ProjectionD9Device29_right rIL_w16ProjectionD9Device29_right 176 26 106 0 0 = (107847, 1175724) := by decide +kernel
private theorem w16ProjectionD9Device29_right_1 : pluckerChunk 82 25 25 10 107 8 13 cML_w16ProjectionD9Device29_right rIL_w16ProjectionD9Device29_right 176 26 80 107847 1175724 = (316372, 6153765) := by decide +kernel
private theorem w16ProjectionD9Device29_right_2 : pluckerChunk 82 25 25 10 107 8 13 cML_w16ProjectionD9Device29_right rIL_w16ProjectionD9Device29_right 176 26 54 316372 6153765 = (406036, 10495259) := by decide +kernel
private theorem w16ProjectionD9Device29_right_3 : pluckerChunk 82 25 25 10 107 8 13 cML_w16ProjectionD9Device29_right rIL_w16ProjectionD9Device29_right 176 26 28 406036 10495259 = (411238, 10853086) := by decide +kernel
private theorem w16ProjectionD9Device29_right_4 : pluckerChunk 82 25 25 10 107 8 13 cML_w16ProjectionD9Device29_right rIL_w16ProjectionD9Device29_right 176 26 2 411238 10853086 = (411238, 10853086) := by decide +kernel
private theorem w16ProjectionD9Device29_right_5 : pluckerChunk 82 25 25 10 107 8 13 cML_w16ProjectionD9Device29_right rIL_w16ProjectionD9Device29_right 176 2 0 411238 10853086 = (411238, 10853086) := by decide +kernel
private theorem w16ProjectionD9Device29_right : pluckerUGFast 82 25 25 10 107 8 = (411238, 10853086) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device29_right root_w16ProjectionD9Device29_right cm_w16ProjectionD9Device29_right rl_w16ProjectionD9Device29_right
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device29_right_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device29_right_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device29_right_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device29_right_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device29_right_4]
  exact w16ProjectionD9Device29_right_5
private def cML_w16ProjectionD9Device29_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w16ProjectionD9Device29_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem cMF_w16ProjectionD9Device29_left : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_w16ProjectionD9Device29_left : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w16ProjectionD9Device29_left : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_w16ProjectionD9Device29_left := by decide +kernel
private theorem rl_w16ProjectionD9Device29_left : buildRInf 2 176 200 1 = rIL_w16ProjectionD9Device29_left := by decide +kernel
private theorem w16ProjectionD9Device29_left_0 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device29_left rIL_w16ProjectionD9Device29_left 176 26 106 0 0 = (118155, 577864) := by decide +kernel
private theorem w16ProjectionD9Device29_left_1 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device29_left rIL_w16ProjectionD9Device29_left 176 26 80 118155 577864 = (366140, 4423998) := by decide +kernel
private theorem w16ProjectionD9Device29_left_2 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device29_left rIL_w16ProjectionD9Device29_left 176 26 54 366140 4423998 = (498246, 9663128) := by decide +kernel
private theorem w16ProjectionD9Device29_left_3 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device29_left rIL_w16ProjectionD9Device29_left 176 26 28 498246 9663128 = (523246, 11189361) := by decide +kernel
private theorem w16ProjectionD9Device29_left_4 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device29_left rIL_w16ProjectionD9Device29_left 176 26 2 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem w16ProjectionD9Device29_left_5 : pluckerChunk 82 25 25 10 107 2 13 cML_w16ProjectionD9Device29_left rIL_w16ProjectionD9Device29_left 176 2 0 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem w16ProjectionD9Device29_left : pluckerUGFast 82 25 25 10 107 2 = (523246, 11189361) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device29_left root_w16ProjectionD9Device29_left cm_w16ProjectionD9Device29_left rl_w16ProjectionD9Device29_left
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device29_left_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device29_left_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device29_left_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device29_left_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device29_left_4]
  exact w16ProjectionD9Device29_left_5
theorem w16ProjectionD9Device29_ok : proved 2601 2750 w16ProjectionD9Device29 := by
  change skewCheck 2601 2750 179 2 ⟨60,82,25,25,10,8,158⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device29_count w16ProjectionD9Device29_rank w16ProjectionD9Device29_left w16ProjectionD9Device29_right (by decide +kernel)

def w16ProjectionD9Device30 : Device := ⟨⟨79,108,32,32,13,22,232⟩, 269, 2⟩
private theorem w16ProjectionD9Device30_count : triStatsFast 108 32 32 13 = (26040, 1607550, 529725) := by decide +kernel
private theorem w16ProjectionD9Device30_rank_0 : triRankChunk 79 32 32 13 70 39 0 = 263231 := by decide +kernel
private theorem w16ProjectionD9Device30_rank_1 : triRankChunk 79 32 32 13 39 0 263231 = 605041 := by decide +kernel
private theorem w16ProjectionD9Device30_rank : triRankFastB 79 108 32 32 13 = 605041 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device30_rank_0]
  exact w16ProjectionD9Device30_rank_1
private def cML_w16ProjectionD9Device30_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w16ProjectionD9Device30_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_w16ProjectionD9Device30_right : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_w16ProjectionD9Device30_right : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w16ProjectionD9Device30_right : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_w16ProjectionD9Device30_right := by decide +kernel
private theorem rl_w16ProjectionD9Device30_right : buildRInf 22 280 200 1 = rIL_w16ProjectionD9Device30_right := by decide +kernel
private theorem w16ProjectionD9Device30_right_0 : pluckerChunk 108 32 32 13 140 22 16 cML_w16ProjectionD9Device30_right rIL_w16ProjectionD9Device30_right 280 26 146 0 0 = (129451, 3217017) := by decide +kernel
private theorem w16ProjectionD9Device30_right_1 : pluckerChunk 108 32 32 13 140 22 16 cML_w16ProjectionD9Device30_right rIL_w16ProjectionD9Device30_right 280 26 120 129451 3217017 = (543155, 17102574) := by decide +kernel
private theorem w16ProjectionD9Device30_right_2 : pluckerChunk 108 32 32 13 140 22 16 cML_w16ProjectionD9Device30_right rIL_w16ProjectionD9Device30_right 280 26 94 543155 17102574 = (789765, 31377094) := by decide +kernel
private theorem w16ProjectionD9Device30_right_3 : pluckerChunk 108 32 32 13 140 22 16 cML_w16ProjectionD9Device30_right rIL_w16ProjectionD9Device30_right 280 26 68 789765 31377094 = (853656, 36548022) := by decide +kernel
private theorem w16ProjectionD9Device30_right_4 : pluckerChunk 108 32 32 13 140 22 16 cML_w16ProjectionD9Device30_right rIL_w16ProjectionD9Device30_right 280 26 42 853656 36548022 = (853665, 36548981) := by decide +kernel
private theorem w16ProjectionD9Device30_right_5 : pluckerChunk 108 32 32 13 140 22 16 cML_w16ProjectionD9Device30_right rIL_w16ProjectionD9Device30_right 280 26 16 853665 36548981 = (853665, 36548981) := by decide +kernel
private theorem w16ProjectionD9Device30_right_6 : pluckerChunk 108 32 32 13 140 22 16 cML_w16ProjectionD9Device30_right rIL_w16ProjectionD9Device30_right 280 16 0 853665 36548981 = (853665, 36548981) := by decide +kernel
private theorem w16ProjectionD9Device30_right : pluckerUGFast 108 32 32 13 140 22 = (853665, 36548981) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device30_right root_w16ProjectionD9Device30_right cm_w16ProjectionD9Device30_right rl_w16ProjectionD9Device30_right
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device30_right_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device30_right_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device30_right_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device30_right_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device30_right_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device30_right_5]
  exact w16ProjectionD9Device30_right_6
private def cML_w16ProjectionD9Device30_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w16ProjectionD9Device30_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263]
private theorem cMF_w16ProjectionD9Device30_left : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_w16ProjectionD9Device30_left : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w16ProjectionD9Device30_left : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_w16ProjectionD9Device30_left := by decide +kernel
private theorem rl_w16ProjectionD9Device30_left : buildRInf 2 280 200 1 = rIL_w16ProjectionD9Device30_left := by decide +kernel
private theorem w16ProjectionD9Device30_left_0 : pluckerChunk 108 32 32 13 140 2 16 cML_w16ProjectionD9Device30_left rIL_w16ProjectionD9Device30_left 280 26 146 0 0 = (164031, 794457) := by decide +kernel
private theorem w16ProjectionD9Device30_left_1 : pluckerChunk 108 32 32 13 140 2 16 cML_w16ProjectionD9Device30_left rIL_w16ProjectionD9Device30_left 280 26 120 164031 794457 = (736296, 7209013) := by decide +kernel
private theorem w16ProjectionD9Device30_left_2 : pluckerChunk 108 32 32 13 140 2 16 cML_w16ProjectionD9Device30_left rIL_w16ProjectionD9Device30_left 280 26 94 736296 7209013 = (1167726, 21337671) := by decide +kernel
private theorem w16ProjectionD9Device30_left_3 : pluckerChunk 108 32 32 13 140 2 16 cML_w16ProjectionD9Device30_left rIL_w16ProjectionD9Device30_left 280 26 68 1167726 21337671 = (1409942, 35376007) := by decide +kernel
private theorem w16ProjectionD9Device30_left_4 : pluckerChunk 108 32 32 13 140 2 16 cML_w16ProjectionD9Device30_left rIL_w16ProjectionD9Device30_left 280 26 42 1409942 35376007 = (1474759, 40608429) := by decide +kernel
private theorem w16ProjectionD9Device30_left_5 : pluckerChunk 108 32 32 13 140 2 16 cML_w16ProjectionD9Device30_left rIL_w16ProjectionD9Device30_left 280 26 16 1474759 40608429 = (1475088, 40642038) := by decide +kernel
private theorem w16ProjectionD9Device30_left_6 : pluckerChunk 108 32 32 13 140 2 16 cML_w16ProjectionD9Device30_left rIL_w16ProjectionD9Device30_left 280 16 0 1475088 40642038 = (1475088, 40642038) := by decide +kernel
private theorem w16ProjectionD9Device30_left : pluckerUGFast 108 32 32 13 140 2 = (1475088, 40642038) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device30_left root_w16ProjectionD9Device30_left cm_w16ProjectionD9Device30_left rl_w16ProjectionD9Device30_left
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device30_left_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device30_left_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device30_left_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device30_left_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device30_left_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device30_left_5]
  exact w16ProjectionD9Device30_left_6
theorem w16ProjectionD9Device30_ok : proved 2601 2750 w16ProjectionD9Device30 := by
  change skewCheck 2601 2750 269 2 ⟨79,108,32,32,13,22,232⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device30_count w16ProjectionD9Device30_rank w16ProjectionD9Device30_left w16ProjectionD9Device30_right (by decide +kernel)

def w16ProjectionD9Device31 : Device := ⟨⟨74,101,31,31,13,11,94⟩, 269, 2⟩
private theorem w16ProjectionD9Device31_count : triStatsFast 101 31 31 13 = (23009, 1334123, 454538) := by decide +kernel
private theorem w16ProjectionD9Device31_rank_0 : triRankChunk 74 31 31 13 70 32 0 = 270253 := by decide +kernel
private theorem w16ProjectionD9Device31_rank_1 : triRankChunk 74 31 31 13 32 0 270253 = 499146 := by decide +kernel
private theorem w16ProjectionD9Device31_rank : triRankFastB 74 101 31 31 13 = 499146 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device31_rank_0]
  exact w16ProjectionD9Device31_rank_1
private def cML_w16ProjectionD9Device31_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w16ProjectionD9Device31_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264]
private theorem cMF_w16ProjectionD9Device31_right : cFastB 31 31 13 132 31 31 = 266 := by decide +kernel
private theorem root_w16ProjectionD9Device31_right : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w16ProjectionD9Device31_right : buildCMid 31 31 13 132 (nmin (101 + 1) 31) 0 = cML_w16ProjectionD9Device31_right := by decide +kernel
private theorem rl_w16ProjectionD9Device31_right : buildRInf 11 266 200 1 = rIL_w16ProjectionD9Device31_right := by decide +kernel
private theorem w16ProjectionD9Device31_right_0 : pluckerChunk 101 31 31 13 132 11 16 cML_w16ProjectionD9Device31_right rIL_w16ProjectionD9Device31_right 266 26 137 0 0 = (136367, 1888592) := by decide +kernel
private theorem w16ProjectionD9Device31_right_1 : pluckerChunk 101 31 31 13 132 11 16 cML_w16ProjectionD9Device31_right rIL_w16ProjectionD9Device31_right 266 26 111 136367 1888592 = (560690, 11608082) := by decide +kernel
private theorem w16ProjectionD9Device31_right_2 : pluckerChunk 101 31 31 13 132 11 16 cML_w16ProjectionD9Device31_right rIL_w16ProjectionD9Device31_right 266 26 85 560690 11608082 = (822458, 24035055) := by decide +kernel
private theorem w16ProjectionD9Device31_right_3 : pluckerChunk 101 31 31 13 132 11 16 cML_w16ProjectionD9Device31_right rIL_w16ProjectionD9Device31_right 266 26 59 822458 24035055 = (906810, 30040008) := by decide +kernel
private theorem w16ProjectionD9Device31_right_4 : pluckerChunk 101 31 31 13 132 11 16 cML_w16ProjectionD9Device31_right rIL_w16ProjectionD9Device31_right 266 26 33 906810 30040008 = (907576, 30111509) := by decide +kernel
private theorem w16ProjectionD9Device31_right_5 : pluckerChunk 101 31 31 13 132 11 16 cML_w16ProjectionD9Device31_right rIL_w16ProjectionD9Device31_right 266 26 7 907576 30111509 = (907576, 30111509) := by decide +kernel
private theorem w16ProjectionD9Device31_right_6 : pluckerChunk 101 31 31 13 132 11 16 cML_w16ProjectionD9Device31_right rIL_w16ProjectionD9Device31_right 266 7 0 907576 30111509 = (907576, 30111509) := by decide +kernel
private theorem w16ProjectionD9Device31_right : pluckerUGFast 101 31 31 13 132 11 = (907576, 30111509) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device31_right root_w16ProjectionD9Device31_right cm_w16ProjectionD9Device31_right rl_w16ProjectionD9Device31_right
  rw [show 31 + 132 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device31_right_0]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device31_right_1]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device31_right_2]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device31_right_3]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device31_right_4]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device31_right_5]
  exact w16ProjectionD9Device31_right_6
private def cML_w16ProjectionD9Device31_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w16ProjectionD9Device31_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263]
private theorem cMF_w16ProjectionD9Device31_left : cFastB 31 31 13 132 31 31 = 266 := by decide +kernel
private theorem root_w16ProjectionD9Device31_left : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w16ProjectionD9Device31_left : buildCMid 31 31 13 132 (nmin (101 + 1) 31) 0 = cML_w16ProjectionD9Device31_left := by decide +kernel
private theorem rl_w16ProjectionD9Device31_left : buildRInf 2 266 200 1 = rIL_w16ProjectionD9Device31_left := by decide +kernel
private theorem w16ProjectionD9Device31_left_0 : pluckerChunk 101 31 31 13 132 2 16 cML_w16ProjectionD9Device31_left rIL_w16ProjectionD9Device31_left 266 26 137 0 0 = (151928, 736196) := by decide +kernel
private theorem w16ProjectionD9Device31_left_1 : pluckerChunk 101 31 31 13 132 2 16 cML_w16ProjectionD9Device31_left rIL_w16ProjectionD9Device31_left 266 26 111 151928 736196 = (653989, 6558924) := by decide +kernel
private theorem w16ProjectionD9Device31_left_2 : pluckerChunk 101 31 31 13 132 2 16 cML_w16ProjectionD9Device31_left rIL_w16ProjectionD9Device31_left 266 26 85 653989 6558924 = (1011750, 18590640) := by decide +kernel
private theorem w16ProjectionD9Device31_left_3 : pluckerChunk 101 31 31 13 132 2 16 cML_w16ProjectionD9Device31_left rIL_w16ProjectionD9Device31_left 266 26 59 1011750 18590640 = (1189758, 28999491) := by decide +kernel
private theorem w16ProjectionD9Device31_left_4 : pluckerChunk 101 31 31 13 132 2 16 cML_w16ProjectionD9Device31_left rIL_w16ProjectionD9Device31_left 266 26 33 1189758 28999491 = (1218130, 31261451) := by decide +kernel
private theorem w16ProjectionD9Device31_left_5 : pluckerChunk 101 31 31 13 132 2 16 cML_w16ProjectionD9Device31_left rIL_w16ProjectionD9Device31_left 266 26 7 1218130 31261451 = (1218130, 31261451) := by decide +kernel
private theorem w16ProjectionD9Device31_left_6 : pluckerChunk 101 31 31 13 132 2 16 cML_w16ProjectionD9Device31_left rIL_w16ProjectionD9Device31_left 266 7 0 1218130 31261451 = (1218130, 31261451) := by decide +kernel
private theorem w16ProjectionD9Device31_left : pluckerUGFast 101 31 31 13 132 2 = (1218130, 31261451) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device31_left root_w16ProjectionD9Device31_left cm_w16ProjectionD9Device31_left rl_w16ProjectionD9Device31_left
  rw [show 31 + 132 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device31_left_0]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device31_left_1]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device31_left_2]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device31_left_3]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device31_left_4]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device31_left_5]
  exact w16ProjectionD9Device31_left_6
theorem w16ProjectionD9Device31_ok : proved 2601 2750 w16ProjectionD9Device31 := by
  change skewCheck 2601 2750 269 2 ⟨74,101,31,31,13,11,94⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device31_count w16ProjectionD9Device31_rank w16ProjectionD9Device31_left w16ProjectionD9Device31_right (by decide +kernel)

def w16ProjectionD9Device32 : Device := ⟨⟨52,71,21,21,9,2,62⟩, 179, 1⟩
private theorem w16ProjectionD9Device32_count : triStatsFast 71 21 21 9 = (7995, 324350, 106885) := by decide +kernel
private theorem w16ProjectionD9Device32_rank_0 : triRankChunk 52 21 21 9 70 2 0 = 122989 := by decide +kernel
private theorem w16ProjectionD9Device32_rank_1 : triRankChunk 52 21 21 9 2 0 122989 = 123194 := by decide +kernel
private theorem w16ProjectionD9Device32_rank : triRankFastB 52 71 21 21 9 = 123194 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device32_rank_0]
  exact w16ProjectionD9Device32_rank_1
private def cML_w16ProjectionD9Device32_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_w16ProjectionD9Device32_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_w16ProjectionD9Device32_right : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_w16ProjectionD9Device32_right : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device32_right : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_w16ProjectionD9Device32_right := by decide +kernel
private theorem rl_w16ProjectionD9Device32_right : buildRInf 2 130 200 1 = rIL_w16ProjectionD9Device32_right := by decide +kernel
private theorem w16ProjectionD9Device32_right_0 : pluckerChunk 71 21 21 9 92 2 11 cML_w16ProjectionD9Device32_right rIL_w16ProjectionD9Device32_right 130 26 87 0 0 = (92665, 483840) := by decide +kernel
private theorem w16ProjectionD9Device32_right_1 : pluckerChunk 71 21 21 9 92 2 11 cML_w16ProjectionD9Device32_right rIL_w16ProjectionD9Device32_right 130 26 61 92665 483840 = (232634, 3115351) := by decide +kernel
private theorem w16ProjectionD9Device32_right_2 : pluckerChunk 71 21 21 9 92 2 11 cML_w16ProjectionD9Device32_right rIL_w16ProjectionD9Device32_right 130 26 35 232634 3115351 = (285520, 5357962) := by decide +kernel
private theorem w16ProjectionD9Device32_right_3 : pluckerChunk 71 21 21 9 92 2 11 cML_w16ProjectionD9Device32_right rIL_w16ProjectionD9Device32_right 130 26 9 285520 5357962 = (287075, 5454020) := by decide +kernel
private theorem w16ProjectionD9Device32_right_4 : pluckerChunk 71 21 21 9 92 2 11 cML_w16ProjectionD9Device32_right rIL_w16ProjectionD9Device32_right 130 9 0 287075 5454020 = (287075, 5454020) := by decide +kernel
private theorem w16ProjectionD9Device32_right : pluckerUGFast 71 21 21 9 92 2 = (287075, 5454020) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device32_right root_w16ProjectionD9Device32_right cm_w16ProjectionD9Device32_right rl_w16ProjectionD9Device32_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device32_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device32_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device32_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device32_right_3]
  exact w16ProjectionD9Device32_right_4
private def cML_w16ProjectionD9Device32_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_w16ProjectionD9Device32_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_w16ProjectionD9Device32_left : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_w16ProjectionD9Device32_left : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device32_left : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_w16ProjectionD9Device32_left := by decide +kernel
private theorem rl_w16ProjectionD9Device32_left : buildRInf 1 130 200 1 = rIL_w16ProjectionD9Device32_left := by decide +kernel
private theorem w16ProjectionD9Device32_left_0 : pluckerChunk 71 21 21 9 92 1 11 cML_w16ProjectionD9Device32_left rIL_w16ProjectionD9Device32_left 130 26 87 0 0 = (94391, 391378) := by decide +kernel
private theorem w16ProjectionD9Device32_left_1 : pluckerChunk 71 21 21 9 92 1 11 cML_w16ProjectionD9Device32_left rIL_w16ProjectionD9Device32_left 130 26 61 94391 391378 = (241190, 2867132) := by decide +kernel
private theorem w16ProjectionD9Device32_left_2 : pluckerChunk 71 21 21 9 92 1 11 cML_w16ProjectionD9Device32_left rIL_w16ProjectionD9Device32_left 130 26 35 241190 2867132 = (301176, 5300223) := by decide +kernel
private theorem w16ProjectionD9Device32_left_3 : pluckerChunk 71 21 21 9 92 1 11 cML_w16ProjectionD9Device32_left rIL_w16ProjectionD9Device32_left 130 26 9 301176 5300223 = (304105, 5475618) := by decide +kernel
private theorem w16ProjectionD9Device32_left_4 : pluckerChunk 71 21 21 9 92 1 11 cML_w16ProjectionD9Device32_left rIL_w16ProjectionD9Device32_left 130 9 0 304105 5475618 = (304105, 5475618) := by decide +kernel
private theorem w16ProjectionD9Device32_left : pluckerUGFast 71 21 21 9 92 1 = (304105, 5475618) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device32_left root_w16ProjectionD9Device32_left cm_w16ProjectionD9Device32_left rl_w16ProjectionD9Device32_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device32_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device32_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device32_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device32_left_3]
  exact w16ProjectionD9Device32_left_4
theorem w16ProjectionD9Device32_ok : proved 2601 2750 w16ProjectionD9Device32 := by
  change skewCheck 2601 2750 179 1 ⟨52,71,21,21,9,2,62⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device32_count w16ProjectionD9Device32_rank w16ProjectionD9Device32_left w16ProjectionD9Device32_right (by decide +kernel)

def w16ProjectionD9Device33 : Device := ⟨⟨42,57,17,17,7,1,84⟩, 179, 1⟩
private theorem w16ProjectionD9Device33_count : triStatsFast 57 17 17 7 = (4356, 141988, 46772) := by decide +kernel
private theorem w16ProjectionD9Device33_rank_0 : triRankChunk 42 17 17 7 58 0 0 = 54795 := by decide +kernel
private theorem w16ProjectionD9Device33_rank : triRankFastB 42 57 17 17 7 = 54795 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device33_rank_0
private def cML_w16ProjectionD9Device33_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w16ProjectionD9Device33_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_w16ProjectionD9Device33_right : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem root_w16ProjectionD9Device33_right : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w16ProjectionD9Device33_right : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_w16ProjectionD9Device33_right := by decide +kernel
private theorem rl_w16ProjectionD9Device33_right : buildRInf 1 88 200 1 = rIL_w16ProjectionD9Device33_right := by decide +kernel
private theorem w16ProjectionD9Device33_right_0 : pluckerChunk 57 17 17 7 74 1 9 cML_w16ProjectionD9Device33_right rIL_w16ProjectionD9Device33_right 88 26 65 0 0 = (59912, 293254) := by decide +kernel
private theorem w16ProjectionD9Device33_right_1 : pluckerChunk 57 17 17 7 74 1 9 cML_w16ProjectionD9Device33_right rIL_w16ProjectionD9Device33_right 88 26 39 59912 293254 = (121860, 1552566) := by decide +kernel
private theorem w16ProjectionD9Device33_right_2 : pluckerChunk 57 17 17 7 74 1 9 cML_w16ProjectionD9Device33_right rIL_w16ProjectionD9Device33_right 88 26 13 121860 1552566 = (131336, 1938424) := by decide +kernel
private theorem w16ProjectionD9Device33_right_3 : pluckerChunk 57 17 17 7 74 1 9 cML_w16ProjectionD9Device33_right rIL_w16ProjectionD9Device33_right 88 13 0 131336 1938424 = (131336, 1938424) := by decide +kernel
private theorem w16ProjectionD9Device33_right : pluckerUGFast 57 17 17 7 74 1 = (131336, 1938424) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device33_right root_w16ProjectionD9Device33_right cm_w16ProjectionD9Device33_right rl_w16ProjectionD9Device33_right
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device33_right_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device33_right_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device33_right_2]
  exact w16ProjectionD9Device33_right_3
private def cML_w16ProjectionD9Device33_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w16ProjectionD9Device33_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_w16ProjectionD9Device33_left : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem root_w16ProjectionD9Device33_left : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w16ProjectionD9Device33_left : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_w16ProjectionD9Device33_left := by decide +kernel
private theorem rl_w16ProjectionD9Device33_left : buildRInf 1 88 200 1 = rIL_w16ProjectionD9Device33_left := by decide +kernel
private theorem w16ProjectionD9Device33_left_0 : pluckerChunk 57 17 17 7 74 1 9 cML_w16ProjectionD9Device33_left rIL_w16ProjectionD9Device33_left 88 26 65 0 0 = (59912, 293254) := by decide +kernel
private theorem w16ProjectionD9Device33_left_1 : pluckerChunk 57 17 17 7 74 1 9 cML_w16ProjectionD9Device33_left rIL_w16ProjectionD9Device33_left 88 26 39 59912 293254 = (121860, 1552566) := by decide +kernel
private theorem w16ProjectionD9Device33_left_2 : pluckerChunk 57 17 17 7 74 1 9 cML_w16ProjectionD9Device33_left rIL_w16ProjectionD9Device33_left 88 26 13 121860 1552566 = (131336, 1938424) := by decide +kernel
private theorem w16ProjectionD9Device33_left_3 : pluckerChunk 57 17 17 7 74 1 9 cML_w16ProjectionD9Device33_left rIL_w16ProjectionD9Device33_left 88 13 0 131336 1938424 = (131336, 1938424) := by decide +kernel
private theorem w16ProjectionD9Device33_left : pluckerUGFast 57 17 17 7 74 1 = (131336, 1938424) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device33_left root_w16ProjectionD9Device33_left cm_w16ProjectionD9Device33_left rl_w16ProjectionD9Device33_left
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device33_left_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device33_left_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device33_left_2]
  exact w16ProjectionD9Device33_left_3
theorem w16ProjectionD9Device33_ok : proved 2601 2750 w16ProjectionD9Device33 := by
  change skewCheck 2601 2750 179 1 ⟨42,57,17,17,7,1,84⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device33_count w16ProjectionD9Device33_rank w16ProjectionD9Device33_left w16ProjectionD9Device33_right (by decide +kernel)

def w16ProjectionD9Device34 : Device := ⟨⟨38,52,15,15,6,1,155⟩, 89, 0⟩
private theorem w16ProjectionD9Device34_count : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel
private theorem w16ProjectionD9Device34_rank_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
private theorem w16ProjectionD9Device34_rank : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device34_rank_0
private def cML_w16ProjectionD9Device34_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w16ProjectionD9Device34_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_w16ProjectionD9Device34_right : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_w16ProjectionD9Device34_right : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w16ProjectionD9Device34_right : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_w16ProjectionD9Device34_right := by decide +kernel
private theorem rl_w16ProjectionD9Device34_right : buildRInf 1 70 200 1 = rIL_w16ProjectionD9Device34_right := by decide +kernel
private theorem w16ProjectionD9Device34_right_0 : pluckerChunk 52 15 15 6 67 1 8 cML_w16ProjectionD9Device34_right rIL_w16ProjectionD9Device34_right 70 26 56 0 0 = (46278, 253471) := by decide +kernel
private theorem w16ProjectionD9Device34_right_1 : pluckerChunk 52 15 15 6 67 1 8 cML_w16ProjectionD9Device34_right rIL_w16ProjectionD9Device34_right 70 26 30 46278 253471 = (84133, 1085146) := by decide +kernel
private theorem w16ProjectionD9Device34_right_2 : pluckerChunk 52 15 15 6 67 1 8 cML_w16ProjectionD9Device34_right rIL_w16ProjectionD9Device34_right 70 26 4 84133 1085146 = (86716, 1191345) := by decide +kernel
private theorem w16ProjectionD9Device34_right_3 : pluckerChunk 52 15 15 6 67 1 8 cML_w16ProjectionD9Device34_right rIL_w16ProjectionD9Device34_right 70 4 0 86716 1191345 = (86716, 1191345) := by decide +kernel
private theorem w16ProjectionD9Device34_right : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device34_right root_w16ProjectionD9Device34_right cm_w16ProjectionD9Device34_right rl_w16ProjectionD9Device34_right
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device34_right_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device34_right_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device34_right_2]
  exact w16ProjectionD9Device34_right_3
private def cML_w16ProjectionD9Device34_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w16ProjectionD9Device34_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_w16ProjectionD9Device34_left : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_w16ProjectionD9Device34_left : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w16ProjectionD9Device34_left : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_w16ProjectionD9Device34_left := by decide +kernel
private theorem rl_w16ProjectionD9Device34_left : buildRInf 0 70 200 1 = rIL_w16ProjectionD9Device34_left := by decide +kernel
private theorem w16ProjectionD9Device34_left_0 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD9Device34_left rIL_w16ProjectionD9Device34_left 70 26 56 0 0 = (47930, 196465) := by decide +kernel
private theorem w16ProjectionD9Device34_left_1 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD9Device34_left rIL_w16ProjectionD9Device34_left 70 26 30 47930 196465 = (90117, 1032963) := by decide +kernel
private theorem w16ProjectionD9Device34_left_2 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD9Device34_left rIL_w16ProjectionD9Device34_left 70 26 4 90117 1032963 = (94281, 1196578) := by decide +kernel
private theorem w16ProjectionD9Device34_left_3 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD9Device34_left rIL_w16ProjectionD9Device34_left 70 4 0 94281 1196578 = (94281, 1196578) := by decide +kernel
private theorem w16ProjectionD9Device34_left : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device34_left root_w16ProjectionD9Device34_left cm_w16ProjectionD9Device34_left rl_w16ProjectionD9Device34_left
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device34_left_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device34_left_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device34_left_2]
  exact w16ProjectionD9Device34_left_3
theorem w16ProjectionD9Device34_ok : proved 2601 2750 w16ProjectionD9Device34 := by
  change skewCheck 2601 2750 89 0 ⟨38,52,15,15,6,1,155⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device34_count w16ProjectionD9Device34_rank w16ProjectionD9Device34_left w16ProjectionD9Device34_right (by decide +kernel)

def w16ProjectionD9Device35 : Device := ⟨⟨78,107,31,31,12,21,261⟩, 269, 2⟩
private theorem w16ProjectionD9Device35_count : triStatsFast 107 31 31 12 = (24050, 1466920, 471120) := by decide +kernel
private theorem w16ProjectionD9Device35_rank_0 : triRankChunk 78 31 31 12 70 38 0 = 242683 := by decide +kernel
private theorem w16ProjectionD9Device35_rank_1 : triRankChunk 78 31 31 12 38 0 242683 = 551563 := by decide +kernel
private theorem w16ProjectionD9Device35_rank : triRankFastB 78 107 31 31 12 = 551563 := by
  apply triRankFastB_of_chunk
  rw [show 107 + 1 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device35_rank_0]
  exact w16ProjectionD9Device35_rank_1
private def cML_w16ProjectionD9Device35_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_w16ProjectionD9Device35_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem cMF_w16ProjectionD9Device35_right : cFastB 31 31 12 138 31 31 = 260 := by decide +kernel
private theorem root_w16ProjectionD9Device35_right : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_w16ProjectionD9Device35_right : buildCMid 31 31 12 138 (nmin (107 + 1) 31) 0 = cML_w16ProjectionD9Device35_right := by decide +kernel
private theorem rl_w16ProjectionD9Device35_right : buildRInf 21 260 200 1 = rIL_w16ProjectionD9Device35_right := by decide +kernel
private theorem w16ProjectionD9Device35_right_0 : pluckerChunk 107 31 31 12 138 21 16 cML_w16ProjectionD9Device35_right rIL_w16ProjectionD9Device35_right 260 26 143 0 0 = (129451, 3087566) := by decide +kernel
private theorem w16ProjectionD9Device35_right_1 : pluckerChunk 107 31 31 12 138 21 16 cML_w16ProjectionD9Device35_right rIL_w16ProjectionD9Device35_right 260 26 117 129451 3087566 = (516359, 15936841) := by decide +kernel
private theorem w16ProjectionD9Device35_right_2 : pluckerChunk 107 31 31 12 138 21 16 cML_w16ProjectionD9Device35_right rIL_w16ProjectionD9Device35_right 260 26 91 516359 15936841 = (742195, 28994925) := by decide +kernel
private theorem w16ProjectionD9Device35_right_3 : pluckerChunk 107 31 31 12 138 21 16 cML_w16ProjectionD9Device35_right rIL_w16ProjectionD9Device35_right 260 26 65 742195 28994925 = (798832, 33566237) := by decide +kernel
private theorem w16ProjectionD9Device35_right_4 : pluckerChunk 107 31 31 12 138 21 16 cML_w16ProjectionD9Device35_right rIL_w16ProjectionD9Device35_right 260 26 39 798832 33566237 = (798832, 33566237) := by decide +kernel
private theorem w16ProjectionD9Device35_right_5 : pluckerChunk 107 31 31 12 138 21 16 cML_w16ProjectionD9Device35_right rIL_w16ProjectionD9Device35_right 260 26 13 798832 33566237 = (798832, 33566237) := by decide +kernel
private theorem w16ProjectionD9Device35_right_6 : pluckerChunk 107 31 31 12 138 21 16 cML_w16ProjectionD9Device35_right rIL_w16ProjectionD9Device35_right 260 13 0 798832 33566237 = (798832, 33566237) := by decide +kernel
private theorem w16ProjectionD9Device35_right : pluckerUGFast 107 31 31 12 138 21 = (798832, 33566237) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device35_right root_w16ProjectionD9Device35_right cm_w16ProjectionD9Device35_right rl_w16ProjectionD9Device35_right
  rw [show 31 + 138 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device35_right_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device35_right_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device35_right_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device35_right_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device35_right_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device35_right_5]
  exact w16ProjectionD9Device35_right_6
private def cML_w16ProjectionD9Device35_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_w16ProjectionD9Device35_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247]
private theorem cMF_w16ProjectionD9Device35_left : cFastB 31 31 12 138 31 31 = 260 := by decide +kernel
private theorem root_w16ProjectionD9Device35_left : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_w16ProjectionD9Device35_left : buildCMid 31 31 12 138 (nmin (107 + 1) 31) 0 = cML_w16ProjectionD9Device35_left := by decide +kernel
private theorem rl_w16ProjectionD9Device35_left : buildRInf 2 260 200 1 = rIL_w16ProjectionD9Device35_left := by decide +kernel
private theorem w16ProjectionD9Device35_left_0 : pluckerChunk 107 31 31 12 138 2 16 cML_w16ProjectionD9Device35_left rIL_w16ProjectionD9Device35_left 260 26 143 0 0 = (162302, 786134) := by decide +kernel
private theorem w16ProjectionD9Device35_left_1 : pluckerChunk 107 31 31 12 138 2 16 cML_w16ProjectionD9Device35_left rIL_w16ProjectionD9Device35_left 260 26 117 162302 786134 = (692077, 7035434) := by decide +kernel
private theorem w16ProjectionD9Device35_left_2 : pluckerChunk 107 31 31 12 138 2 16 cML_w16ProjectionD9Device35_left rIL_w16ProjectionD9Device35_left 260 26 91 692077 7035434 = (1080736, 20249523) := by decide +kernel
private theorem w16ProjectionD9Device35_left_3 : pluckerChunk 107 31 31 12 138 2 16 cML_w16ProjectionD9Device35_left rIL_w16ProjectionD9Device35_left 260 26 65 1080736 20249523 = (1293650, 32846263) := by decide +kernel
private theorem w16ProjectionD9Device35_left_4 : pluckerChunk 107 31 31 12 138 2 16 cML_w16ProjectionD9Device35_left rIL_w16ProjectionD9Device35_left 260 26 39 1293650 32846263 = (1344592, 37001228) := by decide +kernel
private theorem w16ProjectionD9Device35_left_5 : pluckerChunk 107 31 31 12 138 2 16 cML_w16ProjectionD9Device35_left rIL_w16ProjectionD9Device35_left 260 26 13 1344592 37001228 = (1344647, 37006936) := by decide +kernel
private theorem w16ProjectionD9Device35_left_6 : pluckerChunk 107 31 31 12 138 2 16 cML_w16ProjectionD9Device35_left rIL_w16ProjectionD9Device35_left 260 13 0 1344647 37006936 = (1344647, 37006936) := by decide +kernel
private theorem w16ProjectionD9Device35_left : pluckerUGFast 107 31 31 12 138 2 = (1344647, 37006936) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device35_left root_w16ProjectionD9Device35_left cm_w16ProjectionD9Device35_left rl_w16ProjectionD9Device35_left
  rw [show 31 + 138 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device35_left_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device35_left_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device35_left_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device35_left_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device35_left_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device35_left_5]
  exact w16ProjectionD9Device35_left_6
theorem w16ProjectionD9Device35_ok : proved 2601 2750 w16ProjectionD9Device35 := by
  change skewCheck 2601 2750 269 2 ⟨78,107,31,31,12,21,261⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device35_count w16ProjectionD9Device35_rank w16ProjectionD9Device35_left w16ProjectionD9Device35_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD9Device36 : Device := ⟨⟨47,64,19,19,7,1,67⟩, 179, 1⟩
private theorem w16ProjectionD9Device36_count : triStatsFast 64 19 19 7 = (5772, 211120, 68372) := by decide +kernel
private theorem w16ProjectionD9Device36_rank_0 : triRankChunk 47 19 19 7 65 0 0 = 80835 := by decide +kernel
private theorem w16ProjectionD9Device36_rank : triRankFastB 47 64 19 19 7 = 80835 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device36_rank_0
private def cML_w16ProjectionD9Device36_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_w16ProjectionD9Device36_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem cMF_w16ProjectionD9Device36_right : cFastB 19 19 7 83 19 19 = 104 := by decide +kernel
private theorem root_w16ProjectionD9Device36_right : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_w16ProjectionD9Device36_right : buildCMid 19 19 7 83 (nmin (64 + 1) 19) 0 = cML_w16ProjectionD9Device36_right := by decide +kernel
private theorem rl_w16ProjectionD9Device36_right : buildRInf 1 104 200 1 = rIL_w16ProjectionD9Device36_right := by decide +kernel
private theorem w16ProjectionD9Device36_right_0 : pluckerChunk 64 19 19 7 83 1 10 cML_w16ProjectionD9Device36_right rIL_w16ProjectionD9Device36_right 104 26 76 0 0 = (75127, 341739) := by decide +kernel
private theorem w16ProjectionD9Device36_right_1 : pluckerChunk 64 19 19 7 83 1 10 cML_w16ProjectionD9Device36_right rIL_w16ProjectionD9Device36_right 104 26 50 75127 341739 = (169930, 2131252) := by decide +kernel
private theorem w16ProjectionD9Device36_right_2 : pluckerChunk 64 19 19 7 83 1 10 cML_w16ProjectionD9Device36_right rIL_w16ProjectionD9Device36_right 104 26 24 169930 2131252 = (196455, 3225209) := by decide +kernel
private theorem w16ProjectionD9Device36_right_3 : pluckerChunk 64 19 19 7 83 1 10 cML_w16ProjectionD9Device36_right rIL_w16ProjectionD9Device36_right 104 24 0 196455 3225209 = (196486, 3227116) := by decide +kernel
private theorem w16ProjectionD9Device36_right : pluckerUGFast 64 19 19 7 83 1 = (196486, 3227116) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device36_right root_w16ProjectionD9Device36_right cm_w16ProjectionD9Device36_right rl_w16ProjectionD9Device36_right
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device36_right_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device36_right_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device36_right_2]
  exact w16ProjectionD9Device36_right_3
private def cML_w16ProjectionD9Device36_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_w16ProjectionD9Device36_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem cMF_w16ProjectionD9Device36_left : cFastB 19 19 7 83 19 19 = 104 := by decide +kernel
private theorem root_w16ProjectionD9Device36_left : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_w16ProjectionD9Device36_left : buildCMid 19 19 7 83 (nmin (64 + 1) 19) 0 = cML_w16ProjectionD9Device36_left := by decide +kernel
private theorem rl_w16ProjectionD9Device36_left : buildRInf 1 104 200 1 = rIL_w16ProjectionD9Device36_left := by decide +kernel
private theorem w16ProjectionD9Device36_left_0 : pluckerChunk 64 19 19 7 83 1 10 cML_w16ProjectionD9Device36_left rIL_w16ProjectionD9Device36_left 104 26 76 0 0 = (75127, 341739) := by decide +kernel
private theorem w16ProjectionD9Device36_left_1 : pluckerChunk 64 19 19 7 83 1 10 cML_w16ProjectionD9Device36_left rIL_w16ProjectionD9Device36_left 104 26 50 75127 341739 = (169930, 2131252) := by decide +kernel
private theorem w16ProjectionD9Device36_left_2 : pluckerChunk 64 19 19 7 83 1 10 cML_w16ProjectionD9Device36_left rIL_w16ProjectionD9Device36_left 104 26 24 169930 2131252 = (196455, 3225209) := by decide +kernel
private theorem w16ProjectionD9Device36_left_3 : pluckerChunk 64 19 19 7 83 1 10 cML_w16ProjectionD9Device36_left rIL_w16ProjectionD9Device36_left 104 24 0 196455 3225209 = (196486, 3227116) := by decide +kernel
private theorem w16ProjectionD9Device36_left : pluckerUGFast 64 19 19 7 83 1 = (196486, 3227116) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device36_left root_w16ProjectionD9Device36_left cm_w16ProjectionD9Device36_left rl_w16ProjectionD9Device36_left
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device36_left_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device36_left_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device36_left_2]
  exact w16ProjectionD9Device36_left_3
theorem w16ProjectionD9Device36_ok : proved 2601 2750 w16ProjectionD9Device36 := by
  change skewCheck 2601 2750 179 1 ⟨47,64,19,19,7,1,67⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device36_count w16ProjectionD9Device36_rank w16ProjectionD9Device36_left w16ProjectionD9Device36_right (by decide +kernel)

def w16ProjectionD9Device37 : Device := ⟨⟨55,75,23,23,9,10,318⟩, 179, 1⟩
private theorem w16ProjectionD9Device37_count : triStatsFast 75 23 23 9 = (9675, 416425, 140120) := by decide +kernel
private theorem w16ProjectionD9Device37_rank_0 : triRankChunk 55 23 23 9 70 6 0 = 154051 := by decide +kernel
private theorem w16ProjectionD9Device37_rank_1 : triRankChunk 55 23 23 9 6 0 154051 = 156921 := by decide +kernel
private theorem w16ProjectionD9Device37_rank : triRankFastB 55 75 23 23 9 = 156921 := by
  apply triRankFastB_of_chunk
  rw [show 75 + 1 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device37_rank_0]
  exact w16ProjectionD9Device37_rank_1
private def cML_w16ProjectionD9Device37_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w16ProjectionD9Device37_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141]
private theorem cMF_w16ProjectionD9Device37_right : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem root_w16ProjectionD9Device37_right : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w16ProjectionD9Device37_right : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_w16ProjectionD9Device37_right := by decide +kernel
private theorem rl_w16ProjectionD9Device37_right : buildRInf 10 150 200 1 = rIL_w16ProjectionD9Device37_right := by decide +kernel
private theorem w16ProjectionD9Device37_right_0 : pluckerChunk 75 23 23 9 98 10 12 cML_w16ProjectionD9Device37_right rIL_w16ProjectionD9Device37_right 150 26 95 0 0 = (89589, 1177602) := by decide +kernel
private theorem w16ProjectionD9Device37_right_1 : pluckerChunk 75 23 23 9 98 10 12 cML_w16ProjectionD9Device37_right rIL_w16ProjectionD9Device37_right 150 26 69 89589 1177602 = (227961, 5002839) := by decide +kernel
private theorem w16ProjectionD9Device37_right_2 : pluckerChunk 75 23 23 9 98 10 12 cML_w16ProjectionD9Device37_right rIL_w16ProjectionD9Device37_right 150 26 43 227961 5002839 = (266717, 6958907) := by decide +kernel
private theorem w16ProjectionD9Device37_right_3 : pluckerChunk 75 23 23 9 98 10 12 cML_w16ProjectionD9Device37_right rIL_w16ProjectionD9Device37_right 150 26 17 266717 6958907 = (266726, 6959569) := by decide +kernel
private theorem w16ProjectionD9Device37_right_4 : pluckerChunk 75 23 23 9 98 10 12 cML_w16ProjectionD9Device37_right rIL_w16ProjectionD9Device37_right 150 17 0 266726 6959569 = (266726, 6959569) := by decide +kernel
private theorem w16ProjectionD9Device37_right : pluckerUGFast 75 23 23 9 98 10 = (266726, 6959569) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device37_right root_w16ProjectionD9Device37_right cm_w16ProjectionD9Device37_right rl_w16ProjectionD9Device37_right
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device37_right_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device37_right_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device37_right_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device37_right_3]
  exact w16ProjectionD9Device37_right_4
private def cML_w16ProjectionD9Device37_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w16ProjectionD9Device37_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem cMF_w16ProjectionD9Device37_left : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem root_w16ProjectionD9Device37_left : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w16ProjectionD9Device37_left : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_w16ProjectionD9Device37_left := by decide +kernel
private theorem rl_w16ProjectionD9Device37_left : buildRInf 1 150 200 1 = rIL_w16ProjectionD9Device37_left := by decide +kernel
private theorem w16ProjectionD9Device37_left_0 : pluckerChunk 75 23 23 9 98 1 12 cML_w16ProjectionD9Device37_left rIL_w16ProjectionD9Device37_left 150 26 95 0 0 = (104836, 418710) := by decide +kernel
private theorem w16ProjectionD9Device37_left_1 : pluckerChunk 75 23 23 9 98 1 12 cML_w16ProjectionD9Device37_left rIL_w16ProjectionD9Device37_left 150 26 69 104836 418710 = (292929, 3298373) := by decide +kernel
private theorem w16ProjectionD9Device37_left_2 : pluckerChunk 75 23 23 9 98 1 12 cML_w16ProjectionD9Device37_left rIL_w16ProjectionD9Device37_left 150 26 43 292929 3298373 = (381838, 6779830) := by decide +kernel
private theorem w16ProjectionD9Device37_left_3 : pluckerChunk 75 23 23 9 98 1 12 cML_w16ProjectionD9Device37_left rIL_w16ProjectionD9Device37_left 150 26 17 381838 6779830 = (391291, 7339971) := by decide +kernel
private theorem w16ProjectionD9Device37_left_4 : pluckerChunk 75 23 23 9 98 1 12 cML_w16ProjectionD9Device37_left rIL_w16ProjectionD9Device37_left 150 17 0 391291 7339971 = (391291, 7339971) := by decide +kernel
private theorem w16ProjectionD9Device37_left : pluckerUGFast 75 23 23 9 98 1 = (391291, 7339971) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device37_left root_w16ProjectionD9Device37_left cm_w16ProjectionD9Device37_left rl_w16ProjectionD9Device37_left
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device37_left_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device37_left_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device37_left_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device37_left_3]
  exact w16ProjectionD9Device37_left_4
theorem w16ProjectionD9Device37_ok : proved 2601 2750 w16ProjectionD9Device37 := by
  change skewCheck 2601 2750 179 1 ⟨55,75,23,23,9,10,318⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device37_count w16ProjectionD9Device37_rank w16ProjectionD9Device37_left w16ProjectionD9Device37_right (by decide +kernel)

def w16ProjectionD9Device38 : Device := ⟨⟨52,71,21,21,9,1,52⟩, 179, 1⟩
private theorem w16ProjectionD9Device38_count : triStatsFast 71 21 21 9 = (7995, 324350, 106885) := by decide +kernel
private theorem w16ProjectionD9Device38_rank_0 : triRankChunk 52 21 21 9 70 2 0 = 122989 := by decide +kernel
private theorem w16ProjectionD9Device38_rank_1 : triRankChunk 52 21 21 9 2 0 122989 = 123194 := by decide +kernel
private theorem w16ProjectionD9Device38_rank : triRankFastB 52 71 21 21 9 = 123194 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device38_rank_0]
  exact w16ProjectionD9Device38_rank_1
private def cML_w16ProjectionD9Device38_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_w16ProjectionD9Device38_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_w16ProjectionD9Device38_right : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_w16ProjectionD9Device38_right : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device38_right : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_w16ProjectionD9Device38_right := by decide +kernel
private theorem rl_w16ProjectionD9Device38_right : buildRInf 1 130 200 1 = rIL_w16ProjectionD9Device38_right := by decide +kernel
private theorem w16ProjectionD9Device38_right_0 : pluckerChunk 71 21 21 9 92 1 11 cML_w16ProjectionD9Device38_right rIL_w16ProjectionD9Device38_right 130 26 87 0 0 = (94391, 391378) := by decide +kernel
private theorem w16ProjectionD9Device38_right_1 : pluckerChunk 71 21 21 9 92 1 11 cML_w16ProjectionD9Device38_right rIL_w16ProjectionD9Device38_right 130 26 61 94391 391378 = (241190, 2867132) := by decide +kernel
private theorem w16ProjectionD9Device38_right_2 : pluckerChunk 71 21 21 9 92 1 11 cML_w16ProjectionD9Device38_right rIL_w16ProjectionD9Device38_right 130 26 35 241190 2867132 = (301176, 5300223) := by decide +kernel
private theorem w16ProjectionD9Device38_right_3 : pluckerChunk 71 21 21 9 92 1 11 cML_w16ProjectionD9Device38_right rIL_w16ProjectionD9Device38_right 130 26 9 301176 5300223 = (304105, 5475618) := by decide +kernel
private theorem w16ProjectionD9Device38_right_4 : pluckerChunk 71 21 21 9 92 1 11 cML_w16ProjectionD9Device38_right rIL_w16ProjectionD9Device38_right 130 9 0 304105 5475618 = (304105, 5475618) := by decide +kernel
private theorem w16ProjectionD9Device38_right : pluckerUGFast 71 21 21 9 92 1 = (304105, 5475618) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device38_right root_w16ProjectionD9Device38_right cm_w16ProjectionD9Device38_right rl_w16ProjectionD9Device38_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device38_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device38_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device38_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device38_right_3]
  exact w16ProjectionD9Device38_right_4
private def cML_w16ProjectionD9Device38_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_w16ProjectionD9Device38_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_w16ProjectionD9Device38_left : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_w16ProjectionD9Device38_left : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device38_left : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_w16ProjectionD9Device38_left := by decide +kernel
private theorem rl_w16ProjectionD9Device38_left : buildRInf 1 130 200 1 = rIL_w16ProjectionD9Device38_left := by decide +kernel
private theorem w16ProjectionD9Device38_left_0 : pluckerChunk 71 21 21 9 92 1 11 cML_w16ProjectionD9Device38_left rIL_w16ProjectionD9Device38_left 130 26 87 0 0 = (94391, 391378) := by decide +kernel
private theorem w16ProjectionD9Device38_left_1 : pluckerChunk 71 21 21 9 92 1 11 cML_w16ProjectionD9Device38_left rIL_w16ProjectionD9Device38_left 130 26 61 94391 391378 = (241190, 2867132) := by decide +kernel
private theorem w16ProjectionD9Device38_left_2 : pluckerChunk 71 21 21 9 92 1 11 cML_w16ProjectionD9Device38_left rIL_w16ProjectionD9Device38_left 130 26 35 241190 2867132 = (301176, 5300223) := by decide +kernel
private theorem w16ProjectionD9Device38_left_3 : pluckerChunk 71 21 21 9 92 1 11 cML_w16ProjectionD9Device38_left rIL_w16ProjectionD9Device38_left 130 26 9 301176 5300223 = (304105, 5475618) := by decide +kernel
private theorem w16ProjectionD9Device38_left_4 : pluckerChunk 71 21 21 9 92 1 11 cML_w16ProjectionD9Device38_left rIL_w16ProjectionD9Device38_left 130 9 0 304105 5475618 = (304105, 5475618) := by decide +kernel
private theorem w16ProjectionD9Device38_left : pluckerUGFast 71 21 21 9 92 1 = (304105, 5475618) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device38_left root_w16ProjectionD9Device38_left cm_w16ProjectionD9Device38_left rl_w16ProjectionD9Device38_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device38_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device38_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device38_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device38_left_3]
  exact w16ProjectionD9Device38_left_4
theorem w16ProjectionD9Device38_ok : proved 2601 2750 w16ProjectionD9Device38 := by
  change skewCheck 2601 2750 179 1 ⟨52,71,21,21,9,1,52⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device38_count w16ProjectionD9Device38_rank w16ProjectionD9Device38_left w16ProjectionD9Device38_right (by decide +kernel)

def w16ProjectionD9Device39 : Device := ⟨⟨55,75,23,23,9,8,170⟩, 179, 1⟩
private theorem w16ProjectionD9Device39_count : triStatsFast 75 23 23 9 = (9675, 416425, 140120) := by decide +kernel
private theorem w16ProjectionD9Device39_rank_0 : triRankChunk 55 23 23 9 70 6 0 = 154051 := by decide +kernel
private theorem w16ProjectionD9Device39_rank_1 : triRankChunk 55 23 23 9 6 0 154051 = 156921 := by decide +kernel
private theorem w16ProjectionD9Device39_rank : triRankFastB 55 75 23 23 9 = 156921 := by
  apply triRankFastB_of_chunk
  rw [show 75 + 1 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device39_rank_0]
  exact w16ProjectionD9Device39_rank_1
private def cML_w16ProjectionD9Device39_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w16ProjectionD9Device39_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148]
private theorem cMF_w16ProjectionD9Device39_right : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem root_w16ProjectionD9Device39_right : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w16ProjectionD9Device39_right : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_w16ProjectionD9Device39_right := by decide +kernel
private theorem rl_w16ProjectionD9Device39_right : buildRInf 8 150 200 1 = rIL_w16ProjectionD9Device39_right := by decide +kernel
private theorem w16ProjectionD9Device39_right_0 : pluckerChunk 75 23 23 9 98 8 12 cML_w16ProjectionD9Device39_right rIL_w16ProjectionD9Device39_right 150 26 95 0 0 = (92944, 1034419) := by decide +kernel
private theorem w16ProjectionD9Device39_right_1 : pluckerChunk 75 23 23 9 98 8 12 cML_w16ProjectionD9Device39_right rIL_w16ProjectionD9Device39_right 150 26 69 92944 1034419 = (239808, 4784260) := by decide +kernel
private theorem w16ProjectionD9Device39_right_2 : pluckerChunk 75 23 23 9 98 8 12 cML_w16ProjectionD9Device39_right rIL_w16ProjectionD9Device39_right 150 26 43 239808 4784260 = (286196, 7050265) := by decide +kernel
private theorem w16ProjectionD9Device39_right_3 : pluckerChunk 75 23 23 9 98 8 12 cML_w16ProjectionD9Device39_right rIL_w16ProjectionD9Device39_right 150 26 17 286196 7050265 = (286372, 7062628) := by decide +kernel
private theorem w16ProjectionD9Device39_right_4 : pluckerChunk 75 23 23 9 98 8 12 cML_w16ProjectionD9Device39_right rIL_w16ProjectionD9Device39_right 150 17 0 286372 7062628 = (286372, 7062628) := by decide +kernel
private theorem w16ProjectionD9Device39_right : pluckerUGFast 75 23 23 9 98 8 = (286372, 7062628) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device39_right root_w16ProjectionD9Device39_right cm_w16ProjectionD9Device39_right rl_w16ProjectionD9Device39_right
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device39_right_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device39_right_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device39_right_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device39_right_3]
  exact w16ProjectionD9Device39_right_4
private def cML_w16ProjectionD9Device39_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w16ProjectionD9Device39_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem cMF_w16ProjectionD9Device39_left : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem root_w16ProjectionD9Device39_left : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w16ProjectionD9Device39_left : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_w16ProjectionD9Device39_left := by decide +kernel
private theorem rl_w16ProjectionD9Device39_left : buildRInf 1 150 200 1 = rIL_w16ProjectionD9Device39_left := by decide +kernel
private theorem w16ProjectionD9Device39_left_0 : pluckerChunk 75 23 23 9 98 1 12 cML_w16ProjectionD9Device39_left rIL_w16ProjectionD9Device39_left 150 26 95 0 0 = (104836, 418710) := by decide +kernel
private theorem w16ProjectionD9Device39_left_1 : pluckerChunk 75 23 23 9 98 1 12 cML_w16ProjectionD9Device39_left rIL_w16ProjectionD9Device39_left 150 26 69 104836 418710 = (292929, 3298373) := by decide +kernel
private theorem w16ProjectionD9Device39_left_2 : pluckerChunk 75 23 23 9 98 1 12 cML_w16ProjectionD9Device39_left rIL_w16ProjectionD9Device39_left 150 26 43 292929 3298373 = (381838, 6779830) := by decide +kernel
private theorem w16ProjectionD9Device39_left_3 : pluckerChunk 75 23 23 9 98 1 12 cML_w16ProjectionD9Device39_left rIL_w16ProjectionD9Device39_left 150 26 17 381838 6779830 = (391291, 7339971) := by decide +kernel
private theorem w16ProjectionD9Device39_left_4 : pluckerChunk 75 23 23 9 98 1 12 cML_w16ProjectionD9Device39_left rIL_w16ProjectionD9Device39_left 150 17 0 391291 7339971 = (391291, 7339971) := by decide +kernel
private theorem w16ProjectionD9Device39_left : pluckerUGFast 75 23 23 9 98 1 = (391291, 7339971) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device39_left root_w16ProjectionD9Device39_left cm_w16ProjectionD9Device39_left rl_w16ProjectionD9Device39_left
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device39_left_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device39_left_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device39_left_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device39_left_3]
  exact w16ProjectionD9Device39_left_4
theorem w16ProjectionD9Device39_ok : proved 2601 2750 w16ProjectionD9Device39 := by
  change skewCheck 2601 2750 179 1 ⟨55,75,23,23,9,8,170⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device39_count w16ProjectionD9Device39_rank w16ProjectionD9Device39_left w16ProjectionD9Device39_right (by decide +kernel)

def w16ProjectionD9Device40 : Device := ⟨⟨68,93,27,27,10,18,279⟩, 279, 1⟩
private theorem w16ProjectionD9Device40_count : triStatsFast 93 27 27 10 = (15939, 845097, 269852) := by decide +kernel
private theorem w16ProjectionD9Device40_rank_0 : triRankChunk 68 27 27 10 70 24 0 = 212953 := by decide +kernel
private theorem w16ProjectionD9Device40_rank_1 : triRankChunk 68 27 27 10 24 0 212953 = 320473 := by decide +kernel
private theorem w16ProjectionD9Device40_rank : triRankFastB 68 93 27 27 10 = 320473 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device40_rank_0]
  exact w16ProjectionD9Device40_rank_1
private def cML_w16ProjectionD9Device40_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_w16ProjectionD9Device40_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem cMF_w16ProjectionD9Device40_right : cFastB 27 27 10 120 27 27 = 198 := by decide +kernel
private theorem root_w16ProjectionD9Device40_right : Nat.sqrt 198 = 14 := by decide +kernel
private theorem cm_w16ProjectionD9Device40_right : buildCMid 27 27 10 120 (nmin (93 + 1) 27) 0 = cML_w16ProjectionD9Device40_right := by decide +kernel
private theorem rl_w16ProjectionD9Device40_right : buildRInf 18 198 200 1 = rIL_w16ProjectionD9Device40_right := by decide +kernel
private theorem w16ProjectionD9Device40_right_0 : pluckerChunk 93 27 27 10 120 18 14 cML_w16ProjectionD9Device40_right rIL_w16ProjectionD9Device40_right 198 26 121 0 0 = (109563, 2289985) := by decide +kernel
private theorem w16ProjectionD9Device40_right_1 : pluckerChunk 93 27 27 10 120 18 14 cML_w16ProjectionD9Device40_right rIL_w16ProjectionD9Device40_right 198 26 95 109563 2289985 = (349921, 10167212) := by decide +kernel
private theorem w16ProjectionD9Device40_right_2 : pluckerChunk 93 27 27 10 120 18 14 cML_w16ProjectionD9Device40_right rIL_w16ProjectionD9Device40_right 198 26 69 349921 10167212 = (457124, 16331596) := by decide +kernel
private theorem w16ProjectionD9Device40_right_3 : pluckerChunk 93 27 27 10 120 18 14 cML_w16ProjectionD9Device40_right rIL_w16ProjectionD9Device40_right 198 26 43 457124 16331596 = (464621, 16918208) := by decide +kernel
private theorem w16ProjectionD9Device40_right_4 : pluckerChunk 93 27 27 10 120 18 14 cML_w16ProjectionD9Device40_right rIL_w16ProjectionD9Device40_right 198 26 17 464621 16918208 = (464621, 16918208) := by decide +kernel
private theorem w16ProjectionD9Device40_right_5 : pluckerChunk 93 27 27 10 120 18 14 cML_w16ProjectionD9Device40_right rIL_w16ProjectionD9Device40_right 198 17 0 464621 16918208 = (464621, 16918208) := by decide +kernel
private theorem w16ProjectionD9Device40_right : pluckerUGFast 93 27 27 10 120 18 = (464621, 16918208) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device40_right root_w16ProjectionD9Device40_right cm_w16ProjectionD9Device40_right rl_w16ProjectionD9Device40_right
  rw [show 27 + 120 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device40_right_0]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device40_right_1]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device40_right_2]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device40_right_3]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device40_right_4]
  exact w16ProjectionD9Device40_right_5
private def cML_w16ProjectionD9Device40_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_w16ProjectionD9Device40_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193]
private theorem cMF_w16ProjectionD9Device40_left : cFastB 27 27 10 120 27 27 = 198 := by decide +kernel
private theorem root_w16ProjectionD9Device40_left : Nat.sqrt 198 = 14 := by decide +kernel
private theorem cm_w16ProjectionD9Device40_left : buildCMid 27 27 10 120 (nmin (93 + 1) 27) 0 = cML_w16ProjectionD9Device40_left := by decide +kernel
private theorem rl_w16ProjectionD9Device40_left : buildRInf 1 198 200 1 = rIL_w16ProjectionD9Device40_left := by decide +kernel
private theorem w16ProjectionD9Device40_left_0 : pluckerChunk 93 27 27 10 120 1 14 cML_w16ProjectionD9Device40_left rIL_w16ProjectionD9Device40_left 198 26 121 0 0 = (138760, 537980) := by decide +kernel
private theorem w16ProjectionD9Device40_left_1 : pluckerChunk 93 27 27 10 120 1 14 cML_w16ProjectionD9Device40_left rIL_w16ProjectionD9Device40_left 198 26 95 138760 537980 = (485548, 4889701) := by decide +kernel
private theorem w16ProjectionD9Device40_left_2 : pluckerChunk 93 27 27 10 120 1 14 cML_w16ProjectionD9Device40_left rIL_w16ProjectionD9Device40_left 198 26 69 485548 4889701 = (707796, 12885026) := by decide +kernel
private theorem w16ProjectionD9Device40_left_3 : pluckerChunk 93 27 27 10 120 1 14 cML_w16ProjectionD9Device40_left rIL_w16ProjectionD9Device40_left 198 26 43 707796 12885026 = (796997, 18242519) := by decide +kernel
private theorem w16ProjectionD9Device40_left_4 : pluckerChunk 93 27 27 10 120 1 14 cML_w16ProjectionD9Device40_left rIL_w16ProjectionD9Device40_left 198 26 17 796997 18242519 = (801967, 18640133) := by decide +kernel
private theorem w16ProjectionD9Device40_left_5 : pluckerChunk 93 27 27 10 120 1 14 cML_w16ProjectionD9Device40_left rIL_w16ProjectionD9Device40_left 198 17 0 801967 18640133 = (801967, 18640133) := by decide +kernel
private theorem w16ProjectionD9Device40_left : pluckerUGFast 93 27 27 10 120 1 = (801967, 18640133) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device40_left root_w16ProjectionD9Device40_left cm_w16ProjectionD9Device40_left rl_w16ProjectionD9Device40_left
  rw [show 27 + 120 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device40_left_0]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device40_left_1]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device40_left_2]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device40_left_3]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device40_left_4]
  exact w16ProjectionD9Device40_left_5
theorem w16ProjectionD9Device40_ok : proved 2601 2750 w16ProjectionD9Device40 := by
  change skewCheck 2601 2750 279 1 ⟨68,93,27,27,10,18,279⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device40_count w16ProjectionD9Device40_rank w16ProjectionD9Device40_left w16ProjectionD9Device40_right (by decide +kernel)

def w16ProjectionD9Device41 : Device := ⟨⟨70,95,30,30,13,11,83⟩, 279, 1⟩
private theorem w16ProjectionD9Device41_count : triStatsFast 95 30 30 13 = (20412, 1117221, 391125) := by decide +kernel
private theorem w16ProjectionD9Device41_rank_0 : triRankChunk 70 30 30 13 70 26 0 = 275355 := by decide +kernel
private theorem w16ProjectionD9Device41_rank_1 : triRankChunk 70 30 30 13 26 0 275355 = 420259 := by decide +kernel
private theorem w16ProjectionD9Device41_rank : triRankFastB 70 95 30 30 13 = 420259 := by
  apply triRankFastB_of_chunk
  rw [show 95 + 1 = 70 + 26 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device41_rank_0]
  exact w16ProjectionD9Device41_rank_1
private def cML_w16ProjectionD9Device41_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w16ProjectionD9Device41_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem cMF_w16ProjectionD9Device41_right : cFastB 30 30 13 125 30 30 = 252 := by decide +kernel
private theorem root_w16ProjectionD9Device41_right : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w16ProjectionD9Device41_right : buildCMid 30 30 13 125 (nmin (95 + 1) 30) 0 = cML_w16ProjectionD9Device41_right := by decide +kernel
private theorem rl_w16ProjectionD9Device41_right : buildRInf 11 252 200 1 = rIL_w16ProjectionD9Device41_right := by decide +kernel
private theorem w16ProjectionD9Device41_right_0 : pluckerChunk 95 30 30 13 125 11 15 cML_w16ProjectionD9Device41_right rIL_w16ProjectionD9Device41_right 252 26 129 0 0 = (125993, 1745288) := by decide +kernel
private theorem w16ProjectionD9Device41_right_1 : pluckerChunk 95 30 30 13 125 11 15 cML_w16ProjectionD9Device41_right rIL_w16ProjectionD9Device41_right 252 26 103 125993 1745288 = (491905, 10314750) := by decide +kernel
private theorem w16ProjectionD9Device41_right_2 : pluckerChunk 95 30 30 13 125 11 15 cML_w16ProjectionD9Device41_right rIL_w16ProjectionD9Device41_right 252 26 77 491905 10314750 = (698111, 20230734) := by decide +kernel
private theorem w16ProjectionD9Device41_right_3 : pluckerChunk 95 30 30 13 125 11 15 cML_w16ProjectionD9Device41_right rIL_w16ProjectionD9Device41_right 252 26 51 698111 20230734 = (743755, 23446545) := by decide +kernel
private theorem w16ProjectionD9Device41_right_4 : pluckerChunk 95 30 30 13 125 11 15 cML_w16ProjectionD9Device41_right rIL_w16ProjectionD9Device41_right 252 26 25 743755 23446545 = (743755, 23446545) := by decide +kernel
private theorem w16ProjectionD9Device41_right_5 : pluckerChunk 95 30 30 13 125 11 15 cML_w16ProjectionD9Device41_right rIL_w16ProjectionD9Device41_right 252 25 0 743755 23446545 = (743755, 23446545) := by decide +kernel
private theorem w16ProjectionD9Device41_right : pluckerUGFast 95 30 30 13 125 11 = (743755, 23446545) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device41_right root_w16ProjectionD9Device41_right cm_w16ProjectionD9Device41_right rl_w16ProjectionD9Device41_right
  rw [show 30 + 125 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device41_right_0]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device41_right_1]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device41_right_2]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device41_right_3]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device41_right_4]
  exact w16ProjectionD9Device41_right_5
private def cML_w16ProjectionD9Device41_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w16ProjectionD9Device41_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237]
private theorem cMF_w16ProjectionD9Device41_left : cFastB 30 30 13 125 30 30 = 252 := by decide +kernel
private theorem root_w16ProjectionD9Device41_left : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w16ProjectionD9Device41_left : buildCMid 30 30 13 125 (nmin (95 + 1) 30) 0 = cML_w16ProjectionD9Device41_left := by decide +kernel
private theorem rl_w16ProjectionD9Device41_left : buildRInf 1 252 200 1 = rIL_w16ProjectionD9Device41_left := by decide +kernel
private theorem w16ProjectionD9Device41_left_0 : pluckerChunk 95 30 30 13 125 1 15 cML_w16ProjectionD9Device41_left rIL_w16ProjectionD9Device41_left 252 26 129 0 0 = (143283, 551298) := by decide +kernel
private theorem w16ProjectionD9Device41_left_1 : pluckerChunk 95 30 30 13 125 1 15 cML_w16ProjectionD9Device41_left rIL_w16ProjectionD9Device41_left 252 26 103 143283 551298 = (594661, 5282407) := by decide +kernel
private theorem w16ProjectionD9Device41_left_2 : pluckerChunk 95 30 30 13 125 1 15 cML_w16ProjectionD9Device41_left rIL_w16ProjectionD9Device41_left 252 26 77 594661 5282407 = (906032, 15306593) := by decide +kernel
private theorem w16ProjectionD9Device41_left_3 : pluckerChunk 95 30 30 13 125 1 15 cML_w16ProjectionD9Device41_left rIL_w16ProjectionD9Device41_left 252 26 51 906032 15306593 = (1047497, 23324327) := by decide +kernel
private theorem w16ProjectionD9Device41_left_4 : pluckerChunk 95 30 30 13 125 1 15 cML_w16ProjectionD9Device41_left rIL_w16ProjectionD9Device41_left 252 26 25 1047497 23324327 = (1062881, 24511004) := by decide +kernel
private theorem w16ProjectionD9Device41_left_5 : pluckerChunk 95 30 30 13 125 1 15 cML_w16ProjectionD9Device41_left rIL_w16ProjectionD9Device41_left 252 25 0 1062881 24511004 = (1062881, 24511004) := by decide +kernel
private theorem w16ProjectionD9Device41_left : pluckerUGFast 95 30 30 13 125 1 = (1062881, 24511004) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device41_left root_w16ProjectionD9Device41_left cm_w16ProjectionD9Device41_left rl_w16ProjectionD9Device41_left
  rw [show 30 + 125 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device41_left_0]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device41_left_1]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device41_left_2]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device41_left_3]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device41_left_4]
  exact w16ProjectionD9Device41_left_5
theorem w16ProjectionD9Device41_ok : proved 2601 2750 w16ProjectionD9Device41 := by
  change skewCheck 2601 2750 279 1 ⟨70,95,30,30,13,11,83⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device41_count w16ProjectionD9Device41_rank w16ProjectionD9Device41_left w16ProjectionD9Device41_right (by decide +kernel)

def w16ProjectionD9Device42 : Device := ⟨⟨60,82,25,25,11,4,58⟩, 279, 1⟩
private theorem w16ProjectionD9Device42_count : triStatsFast 82 25 25 11 = (12690, 596850, 202752) := by decide +kernel
private theorem w16ProjectionD9Device42_rank_0 : triRankChunk 60 25 25 11 70 13 0 = 200513 := by decide +kernel
private theorem w16ProjectionD9Device42_rank_1 : triRankChunk 60 25 25 11 13 0 200513 = 223670 := by decide +kernel
private theorem w16ProjectionD9Device42_rank : triRankFastB 60 82 25 25 11 = 223670 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device42_rank_0]
  exact w16ProjectionD9Device42_rank_1
private def cML_w16ProjectionD9Device42_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w16ProjectionD9Device42_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_w16ProjectionD9Device42_right : cFastB 25 25 11 107 25 25 = 180 := by decide +kernel
private theorem root_w16ProjectionD9Device42_right : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w16ProjectionD9Device42_right : buildCMid 25 25 11 107 (nmin (82 + 1) 25) 0 = cML_w16ProjectionD9Device42_right := by decide +kernel
private theorem rl_w16ProjectionD9Device42_right : buildRInf 4 180 200 1 = rIL_w16ProjectionD9Device42_right := by decide +kernel
private theorem w16ProjectionD9Device42_right_0 : pluckerChunk 82 25 25 11 107 4 13 cML_w16ProjectionD9Device42_right rIL_w16ProjectionD9Device42_right 180 26 106 0 0 = (115409, 792441) := by decide +kernel
private theorem w16ProjectionD9Device42_right_1 : pluckerChunk 82 25 25 11 107 4 13 cML_w16ProjectionD9Device42_right rIL_w16ProjectionD9Device42_right 180 26 80 115409 792441 = (354264, 5217752) := by decide +kernel
private theorem w16ProjectionD9Device42_right_2 : pluckerChunk 82 25 25 11 107 4 13 cML_w16ProjectionD9Device42_right rIL_w16ProjectionD9Device42_right 180 26 54 354264 5217752 = (472694, 10317782) := by decide +kernel
private theorem w16ProjectionD9Device42_right_3 : pluckerChunk 82 25 25 11 107 4 13 cML_w16ProjectionD9Device42_right rIL_w16ProjectionD9Device42_right 180 26 28 472694 10317782 = (488614, 11333428) := by decide +kernel
private theorem w16ProjectionD9Device42_right_4 : pluckerChunk 82 25 25 11 107 4 13 cML_w16ProjectionD9Device42_right rIL_w16ProjectionD9Device42_right 180 26 2 488614 11333428 = (488614, 11333428) := by decide +kernel
private theorem w16ProjectionD9Device42_right_5 : pluckerChunk 82 25 25 11 107 4 13 cML_w16ProjectionD9Device42_right rIL_w16ProjectionD9Device42_right 180 2 0 488614 11333428 = (488614, 11333428) := by decide +kernel
private theorem w16ProjectionD9Device42_right : pluckerUGFast 82 25 25 11 107 4 = (488614, 11333428) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device42_right root_w16ProjectionD9Device42_right cm_w16ProjectionD9Device42_right rl_w16ProjectionD9Device42_right
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device42_right_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device42_right_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device42_right_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device42_right_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device42_right_4]
  exact w16ProjectionD9Device42_right_5
private def cML_w16ProjectionD9Device42_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w16ProjectionD9Device42_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179]
private theorem cMF_w16ProjectionD9Device42_left : cFastB 25 25 11 107 25 25 = 180 := by decide +kernel
private theorem root_w16ProjectionD9Device42_left : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w16ProjectionD9Device42_left : buildCMid 25 25 11 107 (nmin (82 + 1) 25) 0 = cML_w16ProjectionD9Device42_left := by decide +kernel
private theorem rl_w16ProjectionD9Device42_left : buildRInf 1 180 200 1 = rIL_w16ProjectionD9Device42_left := by decide +kernel
private theorem w16ProjectionD9Device42_left_0 : pluckerChunk 82 25 25 11 107 1 13 cML_w16ProjectionD9Device42_left rIL_w16ProjectionD9Device42_left 180 26 106 0 0 = (120594, 465546) := by decide +kernel
private theorem w16ProjectionD9Device42_left_1 : pluckerChunk 82 25 25 11 107 1 13 cML_w16ProjectionD9Device42_left rIL_w16ProjectionD9Device42_left 180 26 80 120594 465546 = (383888, 4027552) := by decide +kernel
private theorem w16ProjectionD9Device42_left_2 : pluckerChunk 82 25 25 11 107 1 13 cML_w16ProjectionD9Device42_left rIL_w16ProjectionD9Device42_left 180 26 54 383888 4027552 = (530424, 9491166) := by decide +kernel
private theorem w16ProjectionD9Device42_left_3 : pluckerChunk 82 25 25 11 107 1 13 cML_w16ProjectionD9Device42_left rIL_w16ProjectionD9Device42_left 180 26 28 530424 9491166 = (563915, 11472889) := by decide +kernel
private theorem w16ProjectionD9Device42_left_4 : pluckerChunk 82 25 25 11 107 1 13 cML_w16ProjectionD9Device42_left rIL_w16ProjectionD9Device42_left 180 26 2 563915 11472889 = (563916, 11472971) := by decide +kernel
private theorem w16ProjectionD9Device42_left_5 : pluckerChunk 82 25 25 11 107 1 13 cML_w16ProjectionD9Device42_left rIL_w16ProjectionD9Device42_left 180 2 0 563916 11472971 = (563916, 11472971) := by decide +kernel
private theorem w16ProjectionD9Device42_left : pluckerUGFast 82 25 25 11 107 1 = (563916, 11472971) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device42_left root_w16ProjectionD9Device42_left cm_w16ProjectionD9Device42_left rl_w16ProjectionD9Device42_left
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device42_left_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device42_left_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device42_left_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device42_left_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device42_left_4]
  exact w16ProjectionD9Device42_left_5
theorem w16ProjectionD9Device42_ok : proved 2601 2750 w16ProjectionD9Device42 := by
  change skewCheck 2601 2750 279 1 ⟨60,82,25,25,11,4,58⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device42_count w16ProjectionD9Device42_rank w16ProjectionD9Device42_left w16ProjectionD9Device42_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD9Device43 : Device := ⟨⟨52,71,21,21,8,3,69⟩, 139, 0⟩
private theorem w16ProjectionD9Device43_count : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem w16ProjectionD9Device43_rank_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem w16ProjectionD9Device43_rank_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
private theorem w16ProjectionD9Device43_rank : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device43_rank_0]
  exact w16ProjectionD9Device43_rank_1
private def cML_w16ProjectionD9Device43_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w16ProjectionD9Device43_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114]
private theorem cMF_w16ProjectionD9Device43_right : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w16ProjectionD9Device43_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device43_right : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w16ProjectionD9Device43_right := by decide +kernel
private theorem rl_w16ProjectionD9Device43_right : buildRInf 3 126 200 1 = rIL_w16ProjectionD9Device43_right := by decide +kernel
private theorem w16ProjectionD9Device43_right_0 : pluckerChunk 71 21 21 8 92 3 11 cML_w16ProjectionD9Device43_right rIL_w16ProjectionD9Device43_right 126 26 87 0 0 = (89399, 568596) := by decide +kernel
private theorem w16ProjectionD9Device43_right_1 : pluckerChunk 71 21 21 8 92 3 11 cML_w16ProjectionD9Device43_right rIL_w16ProjectionD9Device43_right 126 26 61 89399 568596 = (218520, 3247131) := by decide +kernel
private theorem w16ProjectionD9Device43_right_2 : pluckerChunk 71 21 21 8 92 3 11 cML_w16ProjectionD9Device43_right rIL_w16ProjectionD9Device43_right 126 26 35 218520 3247131 = (263197, 5221054) := by decide +kernel
private theorem w16ProjectionD9Device43_right_3 : pluckerChunk 71 21 21 8 92 3 11 cML_w16ProjectionD9Device43_right rIL_w16ProjectionD9Device43_right 126 26 9 263197 5221054 = (263823, 5261111) := by decide +kernel
private theorem w16ProjectionD9Device43_right_4 : pluckerChunk 71 21 21 8 92 3 11 cML_w16ProjectionD9Device43_right rIL_w16ProjectionD9Device43_right 126 9 0 263823 5261111 = (263823, 5261111) := by decide +kernel
private theorem w16ProjectionD9Device43_right : pluckerUGFast 71 21 21 8 92 3 = (263823, 5261111) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device43_right root_w16ProjectionD9Device43_right cm_w16ProjectionD9Device43_right rl_w16ProjectionD9Device43_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device43_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device43_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device43_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device43_right_3]
  exact w16ProjectionD9Device43_right_4
private def cML_w16ProjectionD9Device43_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w16ProjectionD9Device43_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_w16ProjectionD9Device43_left : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w16ProjectionD9Device43_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device43_left : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w16ProjectionD9Device43_left := by decide +kernel
private theorem rl_w16ProjectionD9Device43_left : buildRInf 0 126 200 1 = rIL_w16ProjectionD9Device43_left := by decide +kernel
private theorem w16ProjectionD9Device43_left_0 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device43_left rIL_w16ProjectionD9Device43_left 126 26 87 0 0 = (94516, 294947) := by decide +kernel
private theorem w16ProjectionD9Device43_left_1 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device43_left rIL_w16ProjectionD9Device43_left 126 26 61 94516 294947 = (243598, 2520412) := by decide +kernel
private theorem w16ProjectionD9Device43_left_2 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device43_left rIL_w16ProjectionD9Device43_left 126 26 35 243598 2520412 = (309172, 5050697) := by decide +kernel
private theorem w16ProjectionD9Device43_left_3 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device43_left rIL_w16ProjectionD9Device43_left 126 26 9 309172 5050697 = (313918, 5326452) := by decide +kernel
private theorem w16ProjectionD9Device43_left_4 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device43_left rIL_w16ProjectionD9Device43_left 126 9 0 313918 5326452 = (313918, 5326452) := by decide +kernel
private theorem w16ProjectionD9Device43_left : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device43_left root_w16ProjectionD9Device43_left cm_w16ProjectionD9Device43_left rl_w16ProjectionD9Device43_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device43_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device43_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device43_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device43_left_3]
  exact w16ProjectionD9Device43_left_4
theorem w16ProjectionD9Device43_ok : proved 2601 2750 w16ProjectionD9Device43 := by
  change skewCheck 2601 2750 139 0 ⟨52,71,21,21,8,3,69⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device43_count w16ProjectionD9Device43_rank w16ProjectionD9Device43_left w16ProjectionD9Device43_right (by decide +kernel)

def w16ProjectionD9Device44 : Device := ⟨⟨42,57,17,17,7,1,63⟩, 139, 0⟩
private theorem w16ProjectionD9Device44_count : triStatsFast 57 17 17 7 = (4356, 141988, 46772) := by decide +kernel
private theorem w16ProjectionD9Device44_rank_0 : triRankChunk 42 17 17 7 58 0 0 = 54795 := by decide +kernel
private theorem w16ProjectionD9Device44_rank : triRankFastB 42 57 17 17 7 = 54795 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device44_rank_0
private def cML_w16ProjectionD9Device44_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w16ProjectionD9Device44_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_w16ProjectionD9Device44_right : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem root_w16ProjectionD9Device44_right : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w16ProjectionD9Device44_right : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_w16ProjectionD9Device44_right := by decide +kernel
private theorem rl_w16ProjectionD9Device44_right : buildRInf 1 88 200 1 = rIL_w16ProjectionD9Device44_right := by decide +kernel
private theorem w16ProjectionD9Device44_right_0 : pluckerChunk 57 17 17 7 74 1 9 cML_w16ProjectionD9Device44_right rIL_w16ProjectionD9Device44_right 88 26 65 0 0 = (59912, 293254) := by decide +kernel
private theorem w16ProjectionD9Device44_right_1 : pluckerChunk 57 17 17 7 74 1 9 cML_w16ProjectionD9Device44_right rIL_w16ProjectionD9Device44_right 88 26 39 59912 293254 = (121860, 1552566) := by decide +kernel
private theorem w16ProjectionD9Device44_right_2 : pluckerChunk 57 17 17 7 74 1 9 cML_w16ProjectionD9Device44_right rIL_w16ProjectionD9Device44_right 88 26 13 121860 1552566 = (131336, 1938424) := by decide +kernel
private theorem w16ProjectionD9Device44_right_3 : pluckerChunk 57 17 17 7 74 1 9 cML_w16ProjectionD9Device44_right rIL_w16ProjectionD9Device44_right 88 13 0 131336 1938424 = (131336, 1938424) := by decide +kernel
private theorem w16ProjectionD9Device44_right : pluckerUGFast 57 17 17 7 74 1 = (131336, 1938424) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device44_right root_w16ProjectionD9Device44_right cm_w16ProjectionD9Device44_right rl_w16ProjectionD9Device44_right
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device44_right_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device44_right_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device44_right_2]
  exact w16ProjectionD9Device44_right_3
private def cML_w16ProjectionD9Device44_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w16ProjectionD9Device44_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w16ProjectionD9Device44_left : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem root_w16ProjectionD9Device44_left : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w16ProjectionD9Device44_left : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_w16ProjectionD9Device44_left := by decide +kernel
private theorem rl_w16ProjectionD9Device44_left : buildRInf 0 88 200 1 = rIL_w16ProjectionD9Device44_left := by decide +kernel
private theorem w16ProjectionD9Device44_left_0 : pluckerChunk 57 17 17 7 74 0 9 cML_w16ProjectionD9Device44_left rIL_w16ProjectionD9Device44_left 88 26 65 0 0 = (61622, 224013) := by decide +kernel
private theorem w16ProjectionD9Device44_left_1 : pluckerChunk 57 17 17 7 74 0 9 cML_w16ProjectionD9Device44_left rIL_w16ProjectionD9Device44_left 88 26 39 61622 224013 = (129066, 1444024) := by decide +kernel
private theorem w16ProjectionD9Device44_left_2 : pluckerChunk 57 17 17 7 74 0 9 cML_w16ProjectionD9Device44_left rIL_w16ProjectionD9Device44_left 88 26 13 129066 1444024 = (141940, 1945571) := by decide +kernel
private theorem w16ProjectionD9Device44_left_3 : pluckerChunk 57 17 17 7 74 0 9 cML_w16ProjectionD9Device44_left rIL_w16ProjectionD9Device44_left 88 13 0 141940 1945571 = (141940, 1945571) := by decide +kernel
private theorem w16ProjectionD9Device44_left : pluckerUGFast 57 17 17 7 74 0 = (141940, 1945571) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device44_left root_w16ProjectionD9Device44_left cm_w16ProjectionD9Device44_left rl_w16ProjectionD9Device44_left
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device44_left_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device44_left_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device44_left_2]
  exact w16ProjectionD9Device44_left_3
theorem w16ProjectionD9Device44_ok : proved 2601 2750 w16ProjectionD9Device44 := by
  change skewCheck 2601 2750 139 0 ⟨42,57,17,17,7,1,63⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device44_count w16ProjectionD9Device44_rank w16ProjectionD9Device44_left w16ProjectionD9Device44_right (by decide +kernel)

def w16ProjectionD9Device45 : Device := ⟨⟨37,50,15,15,6,1,110⟩, 139, 0⟩
private theorem w16ProjectionD9Device45_count : triStatsFast 50 15 15 6 = (3045, 87115, 28679) := by decide +kernel
private theorem w16ProjectionD9Device45_rank_0 : triRankChunk 37 15 15 6 51 0 0 = 33998 := by decide +kernel
private theorem w16ProjectionD9Device45_rank : triRankFastB 37 50 15 15 6 = 33998 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device45_rank_0
private def cML_w16ProjectionD9Device45_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w16ProjectionD9Device45_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_w16ProjectionD9Device45_right : cFastB 15 15 6 65 15 15 = 70 := by decide +kernel
private theorem root_w16ProjectionD9Device45_right : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w16ProjectionD9Device45_right : buildCMid 15 15 6 65 (nmin (50 + 1) 15) 0 = cML_w16ProjectionD9Device45_right := by decide +kernel
private theorem rl_w16ProjectionD9Device45_right : buildRInf 1 70 200 1 = rIL_w16ProjectionD9Device45_right := by decide +kernel
private theorem w16ProjectionD9Device45_right_0 : pluckerChunk 50 15 15 6 65 1 8 cML_w16ProjectionD9Device45_right rIL_w16ProjectionD9Device45_right 70 26 54 0 0 = (43996, 240481) := by decide +kernel
private theorem w16ProjectionD9Device45_right_1 : pluckerChunk 50 15 15 6 65 1 8 cML_w16ProjectionD9Device45_right rIL_w16ProjectionD9Device45_right 70 26 28 43996 240481 = (78216, 982435) := by decide +kernel
private theorem w16ProjectionD9Device45_right_2 : pluckerChunk 50 15 15 6 65 1 8 cML_w16ProjectionD9Device45_right rIL_w16ProjectionD9Device45_right 70 26 2 78216 982435 = (79842, 1048454) := by decide +kernel
private theorem w16ProjectionD9Device45_right_3 : pluckerChunk 50 15 15 6 65 1 8 cML_w16ProjectionD9Device45_right rIL_w16ProjectionD9Device45_right 70 2 0 79842 1048454 = (79842, 1048454) := by decide +kernel
private theorem w16ProjectionD9Device45_right : pluckerUGFast 50 15 15 6 65 1 = (79842, 1048454) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device45_right root_w16ProjectionD9Device45_right cm_w16ProjectionD9Device45_right rl_w16ProjectionD9Device45_right
  rw [show 15 + 65 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device45_right_0]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device45_right_1]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device45_right_2]
  exact w16ProjectionD9Device45_right_3
private def cML_w16ProjectionD9Device45_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w16ProjectionD9Device45_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_w16ProjectionD9Device45_left : cFastB 15 15 6 65 15 15 = 70 := by decide +kernel
private theorem root_w16ProjectionD9Device45_left : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w16ProjectionD9Device45_left : buildCMid 15 15 6 65 (nmin (50 + 1) 15) 0 = cML_w16ProjectionD9Device45_left := by decide +kernel
private theorem rl_w16ProjectionD9Device45_left : buildRInf 0 70 200 1 = rIL_w16ProjectionD9Device45_left := by decide +kernel
private theorem w16ProjectionD9Device45_left_0 : pluckerChunk 50 15 15 6 65 0 8 cML_w16ProjectionD9Device45_left rIL_w16ProjectionD9Device45_left 70 26 54 0 0 = (45648, 186779) := by decide +kernel
private theorem w16ProjectionD9Device45_left_1 : pluckerChunk 50 15 15 6 65 0 8 cML_w16ProjectionD9Device45_left rIL_w16ProjectionD9Device45_left 70 26 28 45648 186779 = (84196, 942066) := by decide +kernel
private theorem w16ProjectionD9Device45_left_2 : pluckerChunk 50 15 15 6 65 0 8 cML_w16ProjectionD9Device45_left rIL_w16ProjectionD9Device45_left 70 26 2 84196 942066 = (87073, 1053461) := by decide +kernel
private theorem w16ProjectionD9Device45_left_3 : pluckerChunk 50 15 15 6 65 0 8 cML_w16ProjectionD9Device45_left rIL_w16ProjectionD9Device45_left 70 2 0 87073 1053461 = (87073, 1053461) := by decide +kernel
private theorem w16ProjectionD9Device45_left : pluckerUGFast 50 15 15 6 65 0 = (87073, 1053461) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device45_left root_w16ProjectionD9Device45_left cm_w16ProjectionD9Device45_left rl_w16ProjectionD9Device45_left
  rw [show 15 + 65 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device45_left_0]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device45_left_1]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device45_left_2]
  exact w16ProjectionD9Device45_left_3
theorem w16ProjectionD9Device45_ok : proved 2601 2750 w16ProjectionD9Device45 := by
  change skewCheck 2601 2750 139 0 ⟨37,50,15,15,6,1,110⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device45_count w16ProjectionD9Device45_rank w16ProjectionD9Device45_left w16ProjectionD9Device45_right (by decide +kernel)

def w16ProjectionD9Device46 : Device := ⟨⟨52,71,21,21,8,2,59⟩, 139, 0⟩
private theorem w16ProjectionD9Device46_count : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem w16ProjectionD9Device46_rank_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem w16ProjectionD9Device46_rank_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
private theorem w16ProjectionD9Device46_rank : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device46_rank_0]
  exact w16ProjectionD9Device46_rank_1
private def cML_w16ProjectionD9Device46_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w16ProjectionD9Device46_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_w16ProjectionD9Device46_right : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w16ProjectionD9Device46_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device46_right : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w16ProjectionD9Device46_right := by decide +kernel
private theorem rl_w16ProjectionD9Device46_right : buildRInf 2 126 200 1 = rIL_w16ProjectionD9Device46_right := by decide +kernel
private theorem w16ProjectionD9Device46_right_0 : pluckerChunk 71 21 21 8 92 2 11 cML_w16ProjectionD9Device46_right rIL_w16ProjectionD9Device46_right 126 26 87 0 0 = (91079, 482358) := by decide +kernel
private theorem w16ProjectionD9Device46_right_1 : pluckerChunk 71 21 21 8 92 2 11 cML_w16ProjectionD9Device46_right rIL_w16ProjectionD9Device46_right 126 26 61 91079 482358 = (226043, 3049620) := by decide +kernel
private theorem w16ProjectionD9Device46_right_2 : pluckerChunk 71 21 21 8 92 2 11 cML_w16ProjectionD9Device46_right rIL_w16ProjectionD9Device46_right 126 26 35 226043 3049620 = (276589, 5204221) := by decide +kernel
private theorem w16ProjectionD9Device46_right_3 : pluckerChunk 71 21 21 8 92 2 11 cML_w16ProjectionD9Device46_right rIL_w16ProjectionD9Device46_right 126 26 9 276589 5204221 = (277964, 5289605) := by decide +kernel
private theorem w16ProjectionD9Device46_right_4 : pluckerChunk 71 21 21 8 92 2 11 cML_w16ProjectionD9Device46_right rIL_w16ProjectionD9Device46_right 126 9 0 277964 5289605 = (277964, 5289605) := by decide +kernel
private theorem w16ProjectionD9Device46_right : pluckerUGFast 71 21 21 8 92 2 = (277964, 5289605) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device46_right root_w16ProjectionD9Device46_right cm_w16ProjectionD9Device46_right rl_w16ProjectionD9Device46_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device46_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device46_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device46_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device46_right_3]
  exact w16ProjectionD9Device46_right_4
private def cML_w16ProjectionD9Device46_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w16ProjectionD9Device46_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_w16ProjectionD9Device46_left : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w16ProjectionD9Device46_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device46_left : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w16ProjectionD9Device46_left := by decide +kernel
private theorem rl_w16ProjectionD9Device46_left : buildRInf 0 126 200 1 = rIL_w16ProjectionD9Device46_left := by decide +kernel
private theorem w16ProjectionD9Device46_left_0 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device46_left rIL_w16ProjectionD9Device46_left 126 26 87 0 0 = (94516, 294947) := by decide +kernel
private theorem w16ProjectionD9Device46_left_1 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device46_left rIL_w16ProjectionD9Device46_left 126 26 61 94516 294947 = (243598, 2520412) := by decide +kernel
private theorem w16ProjectionD9Device46_left_2 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device46_left rIL_w16ProjectionD9Device46_left 126 26 35 243598 2520412 = (309172, 5050697) := by decide +kernel
private theorem w16ProjectionD9Device46_left_3 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device46_left rIL_w16ProjectionD9Device46_left 126 26 9 309172 5050697 = (313918, 5326452) := by decide +kernel
private theorem w16ProjectionD9Device46_left_4 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device46_left rIL_w16ProjectionD9Device46_left 126 9 0 313918 5326452 = (313918, 5326452) := by decide +kernel
private theorem w16ProjectionD9Device46_left : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device46_left root_w16ProjectionD9Device46_left cm_w16ProjectionD9Device46_left rl_w16ProjectionD9Device46_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device46_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device46_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device46_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device46_left_3]
  exact w16ProjectionD9Device46_left_4
theorem w16ProjectionD9Device46_ok : proved 2601 2750 w16ProjectionD9Device46 := by
  change skewCheck 2601 2750 139 0 ⟨52,71,21,21,8,2,59⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device46_count w16ProjectionD9Device46_rank w16ProjectionD9Device46_left w16ProjectionD9Device46_right (by decide +kernel)

def w16ProjectionD9Device47 : Device := ⟨⟨39,53,16,16,6,0,72⟩, 89, 0⟩
private theorem w16ProjectionD9Device47_count : triStatsFast 53 16 16 6 = (3542, 107492, 35308) := by decide +kernel
private theorem w16ProjectionD9Device47_rank_0 : triRankChunk 39 16 16 6 54 0 0 = 41306 := by decide +kernel
private theorem w16ProjectionD9Device47_rank : triRankFastB 39 53 16 16 6 = 41306 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device47_rank_0
private def cML_w16ProjectionD9Device47_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_w16ProjectionD9Device47_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_w16ProjectionD9Device47_right : cFastB 16 16 6 69 16 16 = 77 := by decide +kernel
private theorem root_w16ProjectionD9Device47_right : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_w16ProjectionD9Device47_right : buildCMid 16 16 6 69 (nmin (53 + 1) 16) 0 = cML_w16ProjectionD9Device47_right := by decide +kernel
private theorem rl_w16ProjectionD9Device47_right : buildRInf 0 77 200 1 = rIL_w16ProjectionD9Device47_right := by decide +kernel
private theorem w16ProjectionD9Device47_right_0 : pluckerChunk 53 16 16 6 69 0 8 cML_w16ProjectionD9Device47_right rIL_w16ProjectionD9Device47_right 77 26 59 0 0 = (51940, 202467) := by decide +kernel
private theorem w16ProjectionD9Device47_right_1 : pluckerChunk 53 16 16 6 69 0 8 cML_w16ProjectionD9Device47_right rIL_w16ProjectionD9Device47_right 77 26 33 51940 202467 = (101411, 1141052) := by decide +kernel
private theorem w16ProjectionD9Device47_right_2 : pluckerChunk 53 16 16 6 69 0 8 cML_w16ProjectionD9Device47_right rIL_w16ProjectionD9Device47_right 77 26 7 101411 1141052 = (107360, 1371795) := by decide +kernel
private theorem w16ProjectionD9Device47_right_3 : pluckerChunk 53 16 16 6 69 0 8 cML_w16ProjectionD9Device47_right rIL_w16ProjectionD9Device47_right 77 7 0 107360 1371795 = (107360, 1371795) := by decide +kernel
private theorem w16ProjectionD9Device47_right : pluckerUGFast 53 16 16 6 69 0 = (107360, 1371795) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device47_right root_w16ProjectionD9Device47_right cm_w16ProjectionD9Device47_right rl_w16ProjectionD9Device47_right
  rw [show 16 + 69 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device47_right_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device47_right_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device47_right_2]
  exact w16ProjectionD9Device47_right_3
private def cML_w16ProjectionD9Device47_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_w16ProjectionD9Device47_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_w16ProjectionD9Device47_left : cFastB 16 16 6 69 16 16 = 77 := by decide +kernel
private theorem root_w16ProjectionD9Device47_left : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_w16ProjectionD9Device47_left : buildCMid 16 16 6 69 (nmin (53 + 1) 16) 0 = cML_w16ProjectionD9Device47_left := by decide +kernel
private theorem rl_w16ProjectionD9Device47_left : buildRInf 0 77 200 1 = rIL_w16ProjectionD9Device47_left := by decide +kernel
private theorem w16ProjectionD9Device47_left_0 : pluckerChunk 53 16 16 6 69 0 8 cML_w16ProjectionD9Device47_left rIL_w16ProjectionD9Device47_left 77 26 59 0 0 = (51940, 202467) := by decide +kernel
private theorem w16ProjectionD9Device47_left_1 : pluckerChunk 53 16 16 6 69 0 8 cML_w16ProjectionD9Device47_left rIL_w16ProjectionD9Device47_left 77 26 33 51940 202467 = (101411, 1141052) := by decide +kernel
private theorem w16ProjectionD9Device47_left_2 : pluckerChunk 53 16 16 6 69 0 8 cML_w16ProjectionD9Device47_left rIL_w16ProjectionD9Device47_left 77 26 7 101411 1141052 = (107360, 1371795) := by decide +kernel
private theorem w16ProjectionD9Device47_left_3 : pluckerChunk 53 16 16 6 69 0 8 cML_w16ProjectionD9Device47_left rIL_w16ProjectionD9Device47_left 77 7 0 107360 1371795 = (107360, 1371795) := by decide +kernel
private theorem w16ProjectionD9Device47_left : pluckerUGFast 53 16 16 6 69 0 = (107360, 1371795) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device47_left root_w16ProjectionD9Device47_left cm_w16ProjectionD9Device47_left rl_w16ProjectionD9Device47_left
  rw [show 16 + 69 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device47_left_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device47_left_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device47_left_2]
  exact w16ProjectionD9Device47_left_3
theorem w16ProjectionD9Device47_ok : proved 2601 2750 w16ProjectionD9Device47 := by
  change skewCheck 2601 2750 89 0 ⟨39,53,16,16,6,0,72⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device47_count w16ProjectionD9Device47_rank w16ProjectionD9Device47_left w16ProjectionD9Device47_right (by decide +kernel)

def w16ProjectionD9Device48 : Device := ⟨⟨52,71,21,21,8,9,287⟩, 139, 0⟩
private theorem w16ProjectionD9Device48_count : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem w16ProjectionD9Device48_rank_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem w16ProjectionD9Device48_rank_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
private theorem w16ProjectionD9Device48_rank : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device48_rank_0]
  exact w16ProjectionD9Device48_rank_1
private def cML_w16ProjectionD9Device48_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w16ProjectionD9Device48_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121]
private theorem cMF_w16ProjectionD9Device48_right : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w16ProjectionD9Device48_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device48_right : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w16ProjectionD9Device48_right := by decide +kernel
private theorem rl_w16ProjectionD9Device48_right : buildRInf 9 126 200 1 = rIL_w16ProjectionD9Device48_right := by decide +kernel
private theorem w16ProjectionD9Device48_right_0 : pluckerChunk 71 21 21 8 92 9 11 cML_w16ProjectionD9Device48_right rIL_w16ProjectionD9Device48_right 126 26 87 0 0 = (79624, 1000668) := by decide +kernel
private theorem w16ProjectionD9Device48_right_1 : pluckerChunk 71 21 21 8 92 9 11 cML_w16ProjectionD9Device48_right rIL_w16ProjectionD9Device48_right 126 26 61 79624 1000668 = (183442, 3932077) := by decide +kernel
private theorem w16ProjectionD9Device48_right_2 : pluckerChunk 71 21 21 8 92 9 11 cML_w16ProjectionD9Device48_right rIL_w16ProjectionD9Device48_right 126 26 35 183442 3932077 = (206060, 5063397) := by decide +kernel
private theorem w16ProjectionD9Device48_right_3 : pluckerChunk 71 21 21 8 92 9 11 cML_w16ProjectionD9Device48_right rIL_w16ProjectionD9Device48_right 126 26 9 206060 5063397 = (206060, 5063397) := by decide +kernel
private theorem w16ProjectionD9Device48_right_4 : pluckerChunk 71 21 21 8 92 9 11 cML_w16ProjectionD9Device48_right rIL_w16ProjectionD9Device48_right 126 9 0 206060 5063397 = (206060, 5063397) := by decide +kernel
private theorem w16ProjectionD9Device48_right : pluckerUGFast 71 21 21 8 92 9 = (206060, 5063397) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device48_right root_w16ProjectionD9Device48_right cm_w16ProjectionD9Device48_right rl_w16ProjectionD9Device48_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device48_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device48_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device48_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device48_right_3]
  exact w16ProjectionD9Device48_right_4
private def cML_w16ProjectionD9Device48_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w16ProjectionD9Device48_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_w16ProjectionD9Device48_left : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w16ProjectionD9Device48_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device48_left : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w16ProjectionD9Device48_left := by decide +kernel
private theorem rl_w16ProjectionD9Device48_left : buildRInf 0 126 200 1 = rIL_w16ProjectionD9Device48_left := by decide +kernel
private theorem w16ProjectionD9Device48_left_0 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device48_left rIL_w16ProjectionD9Device48_left 126 26 87 0 0 = (94516, 294947) := by decide +kernel
private theorem w16ProjectionD9Device48_left_1 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device48_left rIL_w16ProjectionD9Device48_left 126 26 61 94516 294947 = (243598, 2520412) := by decide +kernel
private theorem w16ProjectionD9Device48_left_2 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device48_left rIL_w16ProjectionD9Device48_left 126 26 35 243598 2520412 = (309172, 5050697) := by decide +kernel
private theorem w16ProjectionD9Device48_left_3 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device48_left rIL_w16ProjectionD9Device48_left 126 26 9 309172 5050697 = (313918, 5326452) := by decide +kernel
private theorem w16ProjectionD9Device48_left_4 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device48_left rIL_w16ProjectionD9Device48_left 126 9 0 313918 5326452 = (313918, 5326452) := by decide +kernel
private theorem w16ProjectionD9Device48_left : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device48_left root_w16ProjectionD9Device48_left cm_w16ProjectionD9Device48_left rl_w16ProjectionD9Device48_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device48_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device48_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device48_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device48_left_3]
  exact w16ProjectionD9Device48_left_4
theorem w16ProjectionD9Device48_ok : proved 2601 2750 w16ProjectionD9Device48 := by
  change skewCheck 2601 2750 139 0 ⟨52,71,21,21,8,9,287⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device48_count w16ProjectionD9Device48_rank w16ProjectionD9Device48_left w16ProjectionD9Device48_right (by decide +kernel)

def w16ProjectionD9Device49 : Device := ⟨⟨52,71,21,21,8,7,152⟩, 139, 0⟩
private theorem w16ProjectionD9Device49_count : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem w16ProjectionD9Device49_rank_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem w16ProjectionD9Device49_rank_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
private theorem w16ProjectionD9Device49_rank : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device49_rank_0]
  exact w16ProjectionD9Device49_rank_1
private def cML_w16ProjectionD9Device49_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w16ProjectionD9Device49_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112]
private theorem cMF_w16ProjectionD9Device49_right : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w16ProjectionD9Device49_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device49_right : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w16ProjectionD9Device49_right := by decide +kernel
private theorem rl_w16ProjectionD9Device49_right : buildRInf 7 126 200 1 = rIL_w16ProjectionD9Device49_right := by decide +kernel
private theorem w16ProjectionD9Device49_right_0 : pluckerChunk 71 21 21 8 92 7 11 cML_w16ProjectionD9Device49_right rIL_w16ProjectionD9Device49_right 126 26 87 0 0 = (82832, 872008) := by decide +kernel
private theorem w16ProjectionD9Device49_right_1 : pluckerChunk 71 21 21 8 92 7 11 cML_w16ProjectionD9Device49_right rIL_w16ProjectionD9Device49_right 126 26 61 82832 872008 = (193852, 3772269) := by decide +kernel
private theorem w16ProjectionD9Device49_right_2 : pluckerChunk 71 21 21 8 92 7 11 cML_w16ProjectionD9Device49_right rIL_w16ProjectionD9Device49_right 126 26 35 193852 3772269 = (222027, 5137194) := by decide +kernel
private theorem w16ProjectionD9Device49_right_3 : pluckerChunk 71 21 21 8 92 7 11 cML_w16ProjectionD9Device49_right rIL_w16ProjectionD9Device49_right 126 26 9 222027 5137194 = (222027, 5137194) := by decide +kernel
private theorem w16ProjectionD9Device49_right_4 : pluckerChunk 71 21 21 8 92 7 11 cML_w16ProjectionD9Device49_right rIL_w16ProjectionD9Device49_right 126 9 0 222027 5137194 = (222027, 5137194) := by decide +kernel
private theorem w16ProjectionD9Device49_right : pluckerUGFast 71 21 21 8 92 7 = (222027, 5137194) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device49_right root_w16ProjectionD9Device49_right cm_w16ProjectionD9Device49_right rl_w16ProjectionD9Device49_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device49_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device49_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device49_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device49_right_3]
  exact w16ProjectionD9Device49_right_4
private def cML_w16ProjectionD9Device49_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w16ProjectionD9Device49_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_w16ProjectionD9Device49_left : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w16ProjectionD9Device49_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device49_left : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w16ProjectionD9Device49_left := by decide +kernel
private theorem rl_w16ProjectionD9Device49_left : buildRInf 0 126 200 1 = rIL_w16ProjectionD9Device49_left := by decide +kernel
private theorem w16ProjectionD9Device49_left_0 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device49_left rIL_w16ProjectionD9Device49_left 126 26 87 0 0 = (94516, 294947) := by decide +kernel
private theorem w16ProjectionD9Device49_left_1 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device49_left rIL_w16ProjectionD9Device49_left 126 26 61 94516 294947 = (243598, 2520412) := by decide +kernel
private theorem w16ProjectionD9Device49_left_2 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device49_left rIL_w16ProjectionD9Device49_left 126 26 35 243598 2520412 = (309172, 5050697) := by decide +kernel
private theorem w16ProjectionD9Device49_left_3 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device49_left rIL_w16ProjectionD9Device49_left 126 26 9 309172 5050697 = (313918, 5326452) := by decide +kernel
private theorem w16ProjectionD9Device49_left_4 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device49_left rIL_w16ProjectionD9Device49_left 126 9 0 313918 5326452 = (313918, 5326452) := by decide +kernel
private theorem w16ProjectionD9Device49_left : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device49_left root_w16ProjectionD9Device49_left cm_w16ProjectionD9Device49_left rl_w16ProjectionD9Device49_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device49_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device49_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device49_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device49_left_3]
  exact w16ProjectionD9Device49_left_4
theorem w16ProjectionD9Device49_ok : proved 2601 2750 w16ProjectionD9Device49 := by
  change skewCheck 2601 2750 139 0 ⟨52,71,21,21,8,7,152⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device49_count w16ProjectionD9Device49_rank w16ProjectionD9Device49_left w16ProjectionD9Device49_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD9Device50 : Device := ⟨⟨63,86,25,25,10,17,218⟩, 233, 0⟩
private theorem w16ProjectionD9Device50_count : triStatsFast 86 25 25 10 = (13112, 643016, 207570) := by decide +kernel
private theorem w16ProjectionD9Device50_rank_0 : triRankChunk 63 25 25 10 70 17 0 = 198255 := by decide +kernel
private theorem w16ProjectionD9Device50_rank_1 : triRankChunk 63 25 25 10 17 0 198255 = 244925 := by decide +kernel
private theorem w16ProjectionD9Device50_rank : triRankFastB 63 86 25 25 10 = 244925 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device50_rank_0]
  exact w16ProjectionD9Device50_rank_1
private def cML_w16ProjectionD9Device50_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w16ProjectionD9Device50_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w16ProjectionD9Device50_right : cFastB 25 25 10 111 25 25 = 176 := by decide +kernel
private theorem root_w16ProjectionD9Device50_right : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w16ProjectionD9Device50_right : buildCMid 25 25 10 111 (nmin (86 + 1) 25) 0 = cML_w16ProjectionD9Device50_right := by decide +kernel
private theorem rl_w16ProjectionD9Device50_right : buildRInf 17 176 200 1 = rIL_w16ProjectionD9Device50_right := by decide +kernel
private theorem w16ProjectionD9Device50_right_0 : pluckerChunk 86 25 25 10 111 17 13 cML_w16ProjectionD9Device50_right rIL_w16ProjectionD9Device50_right 176 26 110 0 0 = (99267, 1975972) := by decide +kernel
private theorem w16ProjectionD9Device50_right_1 : pluckerChunk 86 25 25 10 111 17 13 cML_w16ProjectionD9Device50_right rIL_w16ProjectionD9Device50_right 176 26 84 99267 1975972 = (283247, 8068878) := by decide +kernel
private theorem w16ProjectionD9Device50_right_2 : pluckerChunk 86 25 25 10 111 17 13 cML_w16ProjectionD9Device50_right rIL_w16ProjectionD9Device50_right 176 26 58 283247 8068878 = (348657, 11799208) := by decide +kernel
private theorem w16ProjectionD9Device50_right_3 : pluckerChunk 86 25 25 10 111 17 13 cML_w16ProjectionD9Device50_right rIL_w16ProjectionD9Device50_right 176 26 32 348657 11799208 = (349515, 11866227) := by decide +kernel
private theorem w16ProjectionD9Device50_right_4 : pluckerChunk 86 25 25 10 111 17 13 cML_w16ProjectionD9Device50_right rIL_w16ProjectionD9Device50_right 176 26 6 349515 11866227 = (349515, 11866227) := by decide +kernel
private theorem w16ProjectionD9Device50_right_5 : pluckerChunk 86 25 25 10 111 17 13 cML_w16ProjectionD9Device50_right rIL_w16ProjectionD9Device50_right 176 6 0 349515 11866227 = (349515, 11866227) := by decide +kernel
private theorem w16ProjectionD9Device50_right : pluckerUGFast 86 25 25 10 111 17 = (349515, 11866227) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device50_right root_w16ProjectionD9Device50_right cm_w16ProjectionD9Device50_right rl_w16ProjectionD9Device50_right
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device50_right_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device50_right_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device50_right_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device50_right_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device50_right_4]
  exact w16ProjectionD9Device50_right_5
private def cML_w16ProjectionD9Device50_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w16ProjectionD9Device50_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169]
private theorem cMF_w16ProjectionD9Device50_left : cFastB 25 25 10 111 25 25 = 176 := by decide +kernel
private theorem root_w16ProjectionD9Device50_left : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w16ProjectionD9Device50_left : buildCMid 25 25 10 111 (nmin (86 + 1) 25) 0 = cML_w16ProjectionD9Device50_left := by decide +kernel
private theorem rl_w16ProjectionD9Device50_left : buildRInf 0 176 200 1 = rIL_w16ProjectionD9Device50_left := by decide +kernel
private theorem w16ProjectionD9Device50_left_0 : pluckerChunk 86 25 25 10 111 0 13 cML_w16ProjectionD9Device50_left rIL_w16ProjectionD9Device50_left 176 26 110 0 0 = (128477, 369017) := by decide +kernel
private theorem w16ProjectionD9Device50_left_1 : pluckerChunk 86 25 25 10 111 0 13 cML_w16ProjectionD9Device50_left rIL_w16ProjectionD9Device50_left 176 26 84 128477 369017 = (412804, 3729720) := by decide +kernel
private theorem w16ProjectionD9Device50_left_2 : pluckerChunk 86 25 25 10 111 0 13 cML_w16ProjectionD9Device50_left rIL_w16ProjectionD9Device50_left 176 26 58 412804 3729720 = (585366, 9802462) := by decide +kernel
private theorem w16ProjectionD9Device50_left_3 : pluckerChunk 86 25 25 10 111 0 13 cML_w16ProjectionD9Device50_left rIL_w16ProjectionD9Device50_left 176 26 32 585366 9802462 = (641637, 13088972) := by decide +kernel
private theorem w16ProjectionD9Device50_left_4 : pluckerChunk 86 25 25 10 111 0 13 cML_w16ProjectionD9Device50_left rIL_w16ProjectionD9Device50_left 176 26 6 641637 13088972 = (642515, 13157639) := by decide +kernel
private theorem w16ProjectionD9Device50_left_5 : pluckerChunk 86 25 25 10 111 0 13 cML_w16ProjectionD9Device50_left rIL_w16ProjectionD9Device50_left 176 6 0 642515 13157639 = (642515, 13157639) := by decide +kernel
private theorem w16ProjectionD9Device50_left : pluckerUGFast 86 25 25 10 111 0 = (642515, 13157639) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device50_left root_w16ProjectionD9Device50_left cm_w16ProjectionD9Device50_left rl_w16ProjectionD9Device50_left
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device50_left_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device50_left_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device50_left_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device50_left_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device50_left_4]
  exact w16ProjectionD9Device50_left_5
theorem w16ProjectionD9Device50_ok : proved 2601 2750 w16ProjectionD9Device50 := by
  change skewCheck 2601 2750 233 0 ⟨63,86,25,25,10,17,218⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device50_count w16ProjectionD9Device50_rank w16ProjectionD9Device50_left w16ProjectionD9Device50_right (by decide +kernel)

def w16ProjectionD9Device51 : Device := ⟨⟨113,155,44,44,18,26,347⟩, 25000000, 18⟩
private theorem w16ProjectionD9Device51_count : triStatsFast 155 44 44 18 = (68742, 6060411, 1931730) := by decide +kernel
private theorem w16ProjectionD9Device51_rank_0 : triRankChunk 113 44 44 18 70 86 0 = 305291 := by decide +kernel
private theorem w16ProjectionD9Device51_rank_1 : triRankChunk 113 44 44 18 70 16 305291 = 2200619 := by decide +kernel
private theorem w16ProjectionD9Device51_rank_2 : triRankChunk 113 44 44 18 16 0 2200619 = 2283647 := by decide +kernel
private theorem w16ProjectionD9Device51_rank : triRankFastB 113 155 44 44 18 = 2283647 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 70 + 86 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device51_rank_0]
  rw [show 86 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device51_rank_1]
  exact w16ProjectionD9Device51_rank_2
private def cML_w16ProjectionD9Device51_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_w16ProjectionD9Device51_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507]
private theorem cMF_w16ProjectionD9Device51_right : cFastB 44 44 18 199 44 44 = 513 := by decide +kernel
private theorem root_w16ProjectionD9Device51_right : Nat.sqrt 513 = 22 := by decide +kernel
private theorem cm_w16ProjectionD9Device51_right : buildCMid 44 44 18 199 (nmin (155 + 1) 44) 0 = cML_w16ProjectionD9Device51_right := by decide +kernel
private theorem rl_w16ProjectionD9Device51_right : buildRInf 26 513 200 1 = rIL_w16ProjectionD9Device51_right := by decide +kernel
private theorem w16ProjectionD9Device51_right_0 : pluckerChunk 155 44 44 18 199 26 22 cML_w16ProjectionD9Device51_right rIL_w16ProjectionD9Device51_right 513 26 217 0 0 = (203798, 5877038) := by decide +kernel
private theorem w16ProjectionD9Device51_right_1 : pluckerChunk 155 44 44 18 199 26 22 cML_w16ProjectionD9Device51_right rIL_w16ProjectionD9Device51_right 513 26 191 203798 5877038 = (1259994, 40484597) := by decide +kernel
private theorem w16ProjectionD9Device51_right_2 : pluckerChunk 155 44 44 18 199 26 22 cML_w16ProjectionD9Device51_right rIL_w16ProjectionD9Device51_right 513 26 165 1259994 40484597 = (2346079, 97182134) := by decide +kernel
private theorem w16ProjectionD9Device51_right_3 : pluckerChunk 155 44 44 18 199 26 22 cML_w16ProjectionD9Device51_right rIL_w16ProjectionD9Device51_right 513 26 139 2346079 97182134 = (3085376, 154870011) := by decide +kernel
private theorem w16ProjectionD9Device51_right_4 : pluckerChunk 155 44 44 18 199 26 22 cML_w16ProjectionD9Device51_right rIL_w16ProjectionD9Device51_right 513 26 113 3085376 154870011 = (3477885, 195515126) := by decide +kernel
private theorem w16ProjectionD9Device51_right_5 : pluckerChunk 155 44 44 18 199 26 22 cML_w16ProjectionD9Device51_right rIL_w16ProjectionD9Device51_right 513 26 87 3477885 195515126 = (3556821, 205531742) := by decide +kernel
private theorem w16ProjectionD9Device51_right_6 : pluckerChunk 155 44 44 18 199 26 22 cML_w16ProjectionD9Device51_right rIL_w16ProjectionD9Device51_right 513 26 61 3556821 205531742 = (3556821, 205531742) := by decide +kernel
private theorem w16ProjectionD9Device51_right_7 : pluckerChunk 155 44 44 18 199 26 22 cML_w16ProjectionD9Device51_right rIL_w16ProjectionD9Device51_right 513 26 35 3556821 205531742 = (3556821, 205531742) := by decide +kernel
private theorem w16ProjectionD9Device51_right_8 : pluckerChunk 155 44 44 18 199 26 22 cML_w16ProjectionD9Device51_right rIL_w16ProjectionD9Device51_right 513 26 9 3556821 205531742 = (3556821, 205531742) := by decide +kernel
private theorem w16ProjectionD9Device51_right_9 : pluckerChunk 155 44 44 18 199 26 22 cML_w16ProjectionD9Device51_right rIL_w16ProjectionD9Device51_right 513 9 0 3556821 205531742 = (3556821, 205531742) := by decide +kernel
private theorem w16ProjectionD9Device51_right : pluckerUGFast 155 44 44 18 199 26 = (3556821, 205531742) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device51_right root_w16ProjectionD9Device51_right cm_w16ProjectionD9Device51_right rl_w16ProjectionD9Device51_right
  rw [show 44 + 199 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device51_right_0]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device51_right_1]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device51_right_2]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device51_right_3]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device51_right_4]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device51_right_5]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device51_right_6]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device51_right_7]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device51_right_8]
  exact w16ProjectionD9Device51_right_9
private def cML_w16ProjectionD9Device51_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_w16ProjectionD9Device51_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511]
private theorem cMF_w16ProjectionD9Device51_left : cFastB 44 44 18 199 44 44 = 513 := by decide +kernel
private theorem root_w16ProjectionD9Device51_left : Nat.sqrt 513 = 22 := by decide +kernel
private theorem cm_w16ProjectionD9Device51_left : buildCMid 44 44 18 199 (nmin (155 + 1) 44) 0 = cML_w16ProjectionD9Device51_left := by decide +kernel
private theorem rl_w16ProjectionD9Device51_left : buildRInf 18 513 200 1 = rIL_w16ProjectionD9Device51_left := by decide +kernel
private theorem w16ProjectionD9Device51_left_0 : pluckerChunk 155 44 44 18 199 18 22 cML_w16ProjectionD9Device51_left rIL_w16ProjectionD9Device51_left 513 26 217 0 0 = (217630, 4534550) := by decide +kernel
private theorem w16ProjectionD9Device51_left_1 : pluckerChunk 155 44 44 18 199 18 22 cML_w16ProjectionD9Device51_left rIL_w16ProjectionD9Device51_left 513 26 191 217630 4534550 = (1355793, 32663391) := by decide +kernel
private theorem w16ProjectionD9Device51_left_2 : pluckerChunk 155 44 44 18 199 18 22 cML_w16ProjectionD9Device51_left rIL_w16ProjectionD9Device51_left 513 26 165 1355793 32663391 = (2550818, 85311714) := by decide +kernel
private theorem w16ProjectionD9Device51_left_3 : pluckerChunk 155 44 44 18 199 18 22 cML_w16ProjectionD9Device51_left rIL_w16ProjectionD9Device51_left 513 26 139 2550818 85311714 = (3399055, 144615257) := by decide +kernel
private theorem w16ProjectionD9Device51_left_4 : pluckerChunk 155 44 44 18 199 18 22 cML_w16ProjectionD9Device51_left rIL_w16ProjectionD9Device51_left 513 26 113 3399055 144615257 = (3900504, 192541044) := by decide +kernel
private theorem w16ProjectionD9Device51_left_5 : pluckerChunk 155 44 44 18 199 18 22 cML_w16ProjectionD9Device51_left rIL_w16ProjectionD9Device51_left 513 26 87 3900504 192541044 = (4063310, 212081752) := by decide +kernel
private theorem w16ProjectionD9Device51_left_6 : pluckerChunk 155 44 44 18 199 18 22 cML_w16ProjectionD9Device51_left rIL_w16ProjectionD9Device51_left 513 26 61 4063310 212081752 = (4065990, 212467105) := by decide +kernel
private theorem w16ProjectionD9Device51_left_7 : pluckerChunk 155 44 44 18 199 18 22 cML_w16ProjectionD9Device51_left rIL_w16ProjectionD9Device51_left 513 26 35 4065990 212467105 = (4065990, 212467105) := by decide +kernel
private theorem w16ProjectionD9Device51_left_8 : pluckerChunk 155 44 44 18 199 18 22 cML_w16ProjectionD9Device51_left rIL_w16ProjectionD9Device51_left 513 26 9 4065990 212467105 = (4065990, 212467105) := by decide +kernel
private theorem w16ProjectionD9Device51_left_9 : pluckerChunk 155 44 44 18 199 18 22 cML_w16ProjectionD9Device51_left rIL_w16ProjectionD9Device51_left 513 9 0 4065990 212467105 = (4065990, 212467105) := by decide +kernel
private theorem w16ProjectionD9Device51_left : pluckerUGFast 155 44 44 18 199 18 = (4065990, 212467105) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device51_left root_w16ProjectionD9Device51_left cm_w16ProjectionD9Device51_left rl_w16ProjectionD9Device51_left
  rw [show 44 + 199 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device51_left_0]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device51_left_1]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device51_left_2]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device51_left_3]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device51_left_4]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device51_left_5]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device51_left_6]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device51_left_7]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device51_left_8]
  exact w16ProjectionD9Device51_left_9
theorem w16ProjectionD9Device51_ok : proved 2601 2750 w16ProjectionD9Device51 := by
  change skewCheck 2601 2750 25000000 18 ⟨113,155,44,44,18,26,347⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device51_count w16ProjectionD9Device51_rank w16ProjectionD9Device51_left w16ProjectionD9Device51_right (by decide +kernel)

def w16ProjectionD9Device52 : Device := ⟨⟨76,104,32,32,14,10,65⟩, 459, 1⟩
private theorem w16ProjectionD9Device52_count : triStatsFast 104 32 32 14 = (25365, 1514965, 519685) := by decide +kernel
private theorem w16ProjectionD9Device52_rank_0 : triRankChunk 76 32 32 14 70 35 0 = 279555 := by decide +kernel
private theorem w16ProjectionD9Device52_rank_1 : triRankChunk 76 32 32 14 35 0 279555 = 562655 := by decide +kernel
private theorem w16ProjectionD9Device52_rank : triRankFastB 76 104 32 32 14 = 562655 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device52_rank_0]
  exact w16ProjectionD9Device52_rank_1
private def cML_w16ProjectionD9Device52_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w16ProjectionD9Device52_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276]
private theorem cMF_w16ProjectionD9Device52_right : cFastB 32 32 14 136 32 32 = 285 := by decide +kernel
private theorem root_w16ProjectionD9Device52_right : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w16ProjectionD9Device52_right : buildCMid 32 32 14 136 (nmin (104 + 1) 32) 0 = cML_w16ProjectionD9Device52_right := by decide +kernel
private theorem rl_w16ProjectionD9Device52_right : buildRInf 10 285 200 1 = rIL_w16ProjectionD9Device52_right := by decide +kernel
private theorem w16ProjectionD9Device52_right_0 : pluckerChunk 104 32 32 14 136 10 16 cML_w16ProjectionD9Device52_right rIL_w16ProjectionD9Device52_right 285 26 142 0 0 = (143283, 1840845) := by decide +kernel
private theorem w16ProjectionD9Device52_right_1 : pluckerChunk 104 32 32 14 136 10 16 cML_w16ProjectionD9Device52_right rIL_w16ProjectionD9Device52_right 285 26 116 143283 1840845 = (623544, 12011616) := by decide +kernel
private theorem w16ProjectionD9Device52_right_2 : pluckerChunk 104 32 32 14 136 10 16 cML_w16ProjectionD9Device52_right rIL_w16ProjectionD9Device52_right 285 26 90 623544 12011616 = (938833, 26321990) := by decide +kernel
private theorem w16ProjectionD9Device52_right_3 : pluckerChunk 104 32 32 14 136 10 16 cML_w16ProjectionD9Device52_right rIL_w16ProjectionD9Device52_right 285 26 64 938833 26321990 = (1062087, 34921015) := by decide +kernel
private theorem w16ProjectionD9Device52_right_4 : pluckerChunk 104 32 32 14 136 10 16 cML_w16ProjectionD9Device52_right rIL_w16ProjectionD9Device52_right 285 26 38 1062087 34921015 = (1067006, 35368507) := by decide +kernel
private theorem w16ProjectionD9Device52_right_5 : pluckerChunk 104 32 32 14 136 10 16 cML_w16ProjectionD9Device52_right rIL_w16ProjectionD9Device52_right 285 26 12 1067006 35368507 = (1067006, 35368507) := by decide +kernel
private theorem w16ProjectionD9Device52_right_6 : pluckerChunk 104 32 32 14 136 10 16 cML_w16ProjectionD9Device52_right rIL_w16ProjectionD9Device52_right 285 12 0 1067006 35368507 = (1067006, 35368507) := by decide +kernel
private theorem w16ProjectionD9Device52_right : pluckerUGFast 104 32 32 14 136 10 = (1067006, 35368507) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device52_right root_w16ProjectionD9Device52_right cm_w16ProjectionD9Device52_right rl_w16ProjectionD9Device52_right
  rw [show 32 + 136 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device52_right_0]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device52_right_1]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device52_right_2]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device52_right_3]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device52_right_4]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device52_right_5]
  exact w16ProjectionD9Device52_right_6
private def cML_w16ProjectionD9Device52_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w16ProjectionD9Device52_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem cMF_w16ProjectionD9Device52_left : cFastB 32 32 14 136 32 32 = 285 := by decide +kernel
private theorem root_w16ProjectionD9Device52_left : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w16ProjectionD9Device52_left : buildCMid 32 32 14 136 (nmin (104 + 1) 32) 0 = cML_w16ProjectionD9Device52_left := by decide +kernel
private theorem rl_w16ProjectionD9Device52_left : buildRInf 1 285 200 1 = rIL_w16ProjectionD9Device52_left := by decide +kernel
private theorem w16ProjectionD9Device52_left_0 : pluckerChunk 104 32 32 14 136 1 16 cML_w16ProjectionD9Device52_left rIL_w16ProjectionD9Device52_left 285 26 142 0 0 = (158844, 610644) := by decide +kernel
private theorem w16ProjectionD9Device52_left_1 : pluckerChunk 104 32 32 14 136 1 16 cML_w16ProjectionD9Device52_left rIL_w16ProjectionD9Device52_left 285 26 116 158844 610644 = (723345, 6034994) := by decide +kernel
private theorem w16ProjectionD9Device52_left_2 : pluckerChunk 104 32 32 14 136 1 16 cML_w16ProjectionD9Device52_left rIL_w16ProjectionD9Device52_left 285 26 90 723345 6034994 = (1151783, 18941017) := by decide +kernel
private theorem w16ProjectionD9Device52_left_3 : pluckerChunk 104 32 32 14 136 1 16 cML_w16ProjectionD9Device52_left rIL_w16ProjectionD9Device52_left 285 26 64 1151783 18941017 = (1387798, 31968707) := by decide +kernel
private theorem w16ProjectionD9Device52_left_4 : pluckerChunk 104 32 32 14 136 1 16 cML_w16ProjectionD9Device52_left rIL_w16ProjectionD9Device52_left 285 26 38 1387798 31968707 = (1446818, 36551707) := by decide +kernel
private theorem w16ProjectionD9Device52_left_5 : pluckerChunk 104 32 32 14 136 1 16 cML_w16ProjectionD9Device52_left rIL_w16ProjectionD9Device52_left 285 26 12 1446818 36551707 = (1446978, 36567602) := by decide +kernel
private theorem w16ProjectionD9Device52_left_6 : pluckerChunk 104 32 32 14 136 1 16 cML_w16ProjectionD9Device52_left rIL_w16ProjectionD9Device52_left 285 12 0 1446978 36567602 = (1446978, 36567602) := by decide +kernel
private theorem w16ProjectionD9Device52_left : pluckerUGFast 104 32 32 14 136 1 = (1446978, 36567602) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device52_left root_w16ProjectionD9Device52_left cm_w16ProjectionD9Device52_left rl_w16ProjectionD9Device52_left
  rw [show 32 + 136 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device52_left_0]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device52_left_1]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device52_left_2]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device52_left_3]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device52_left_4]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device52_left_5]
  exact w16ProjectionD9Device52_left_6
theorem w16ProjectionD9Device52_ok : proved 2601 2750 w16ProjectionD9Device52 := by
  change skewCheck 2601 2750 459 1 ⟨76,104,32,32,14,10,65⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device52_count w16ProjectionD9Device52_rank w16ProjectionD9Device52_left w16ProjectionD9Device52_right (by decide +kernel)

def w16ProjectionD9Device53 : Device := ⟨⟨61,83,26,26,11,8,71⟩, 229, 0⟩
private theorem w16ProjectionD9Device53_count : triStatsFast 83 26 26 11 = (13632, 651152, 225518) := by decide +kernel
private theorem w16ProjectionD9Device53_rank_0 : triRankChunk 61 26 26 11 70 14 0 = 216055 := by decide +kernel
private theorem w16ProjectionD9Device53_rank_1 : triRankChunk 61 26 26 11 14 0 216055 = 244562 := by decide +kernel
private theorem w16ProjectionD9Device53_rank : triRankFastB 61 83 26 26 11 = 244562 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device53_rank_0]
  exact w16ProjectionD9Device53_rank_1
private def cML_w16ProjectionD9Device53_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w16ProjectionD9Device53_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181]
private theorem cMF_w16ProjectionD9Device53_right : cFastB 26 26 11 109 26 26 = 192 := by decide +kernel
private theorem root_w16ProjectionD9Device53_right : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w16ProjectionD9Device53_right : buildCMid 26 26 11 109 (nmin (83 + 1) 26) 0 = cML_w16ProjectionD9Device53_right := by decide +kernel
private theorem rl_w16ProjectionD9Device53_right : buildRInf 8 192 200 1 = rIL_w16ProjectionD9Device53_right := by decide +kernel
private theorem w16ProjectionD9Device53_right_0 : pluckerChunk 83 26 26 11 109 8 13 cML_w16ProjectionD9Device53_right rIL_w16ProjectionD9Device53_right 192 26 109 0 0 = (110231, 1198028) := by decide +kernel
private theorem w16ProjectionD9Device53_right_1 : pluckerChunk 83 26 26 11 109 8 13 cML_w16ProjectionD9Device53_right rIL_w16ProjectionD9Device53_right 192 26 83 110231 1198028 = (345323, 6580455) := by decide +kernel
private theorem w16ProjectionD9Device53_right_2 : pluckerChunk 83 26 26 11 109 8 13 cML_w16ProjectionD9Device53_right rIL_w16ProjectionD9Device53_right 192 26 57 345323 6580455 = (450862, 11598792) := by decide +kernel
private theorem w16ProjectionD9Device53_right_3 : pluckerChunk 83 26 26 11 109 8 13 cML_w16ProjectionD9Device53_right rIL_w16ProjectionD9Device53_right 192 26 31 450862 11598792 = (458933, 12147953) := by decide +kernel
private theorem w16ProjectionD9Device53_right_4 : pluckerChunk 83 26 26 11 109 8 13 cML_w16ProjectionD9Device53_right rIL_w16ProjectionD9Device53_right 192 26 5 458933 12147953 = (458933, 12147953) := by decide +kernel
private theorem w16ProjectionD9Device53_right_5 : pluckerChunk 83 26 26 11 109 8 13 cML_w16ProjectionD9Device53_right rIL_w16ProjectionD9Device53_right 192 5 0 458933 12147953 = (458933, 12147953) := by decide +kernel
private theorem w16ProjectionD9Device53_right : pluckerUGFast 83 26 26 11 109 8 = (458933, 12147953) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device53_right root_w16ProjectionD9Device53_right cm_w16ProjectionD9Device53_right rl_w16ProjectionD9Device53_right
  rw [show 26 + 109 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device53_right_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device53_right_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device53_right_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device53_right_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device53_right_4]
  exact w16ProjectionD9Device53_right_5
private def cML_w16ProjectionD9Device53_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w16ProjectionD9Device53_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182]
private theorem cMF_w16ProjectionD9Device53_left : cFastB 26 26 11 109 26 26 = 192 := by decide +kernel
private theorem root_w16ProjectionD9Device53_left : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w16ProjectionD9Device53_left : buildCMid 26 26 11 109 (nmin (83 + 1) 26) 0 = cML_w16ProjectionD9Device53_left := by decide +kernel
private theorem rl_w16ProjectionD9Device53_left : buildRInf 0 192 200 1 = rIL_w16ProjectionD9Device53_left := by decide +kernel
private theorem w16ProjectionD9Device53_left_0 : pluckerChunk 83 26 26 11 109 0 13 cML_w16ProjectionD9Device53_left rIL_w16ProjectionD9Device53_left 192 26 109 0 0 = (124049, 354482) := by decide +kernel
private theorem w16ProjectionD9Device53_left_1 : pluckerChunk 83 26 26 11 109 0 13 cML_w16ProjectionD9Device53_left rIL_w16ProjectionD9Device53_left 192 26 83 124049 354482 = (421111, 3618646) := by decide +kernel
private theorem w16ProjectionD9Device53_left_2 : pluckerChunk 83 26 26 11 109 0 13 cML_w16ProjectionD9Device53_left rIL_w16ProjectionD9Device53_left 192 26 57 421111 3618646 = (598301, 9605432) := by decide +kernel
private theorem w16ProjectionD9Device53_left_3 : pluckerChunk 83 26 26 11 109 0 13 cML_w16ProjectionD9Device53_left rIL_w16ProjectionD9Device53_left 192 26 31 598301 9605432 = (650539, 12562847) := by decide +kernel
private theorem w16ProjectionD9Device53_left_4 : pluckerChunk 83 26 26 11 109 0 13 cML_w16ProjectionD9Device53_left rIL_w16ProjectionD9Device53_left 192 26 5 650539 12562847 = (650945, 12594044) := by decide +kernel
private theorem w16ProjectionD9Device53_left_5 : pluckerChunk 83 26 26 11 109 0 13 cML_w16ProjectionD9Device53_left rIL_w16ProjectionD9Device53_left 192 5 0 650945 12594044 = (650945, 12594044) := by decide +kernel
private theorem w16ProjectionD9Device53_left : pluckerUGFast 83 26 26 11 109 0 = (650945, 12594044) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device53_left root_w16ProjectionD9Device53_left cm_w16ProjectionD9Device53_left rl_w16ProjectionD9Device53_left
  rw [show 26 + 109 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device53_left_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device53_left_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device53_left_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device53_left_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device53_left_4]
  exact w16ProjectionD9Device53_left_5
theorem w16ProjectionD9Device53_ok : proved 2601 2750 w16ProjectionD9Device53 := by
  change skewCheck 2601 2750 229 0 ⟨61,83,26,26,11,8,71⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device53_count w16ProjectionD9Device53_rank w16ProjectionD9Device53_left w16ProjectionD9Device53_right (by decide +kernel)

def w16ProjectionD9Device54 : Device := ⟨⟨55,75,23,23,9,3,51⟩, 229, 0⟩
private theorem w16ProjectionD9Device54_count : triStatsFast 75 23 23 9 = (9675, 416425, 140120) := by decide +kernel
private theorem w16ProjectionD9Device54_rank_0 : triRankChunk 55 23 23 9 70 6 0 = 154051 := by decide +kernel
private theorem w16ProjectionD9Device54_rank_1 : triRankChunk 55 23 23 9 6 0 154051 = 156921 := by decide +kernel
private theorem w16ProjectionD9Device54_rank : triRankFastB 55 75 23 23 9 = 156921 := by
  apply triRankFastB_of_chunk
  rw [show 75 + 1 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device54_rank_0]
  exact w16ProjectionD9Device54_rank_1
private def cML_w16ProjectionD9Device54_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w16ProjectionD9Device54_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138]
private theorem cMF_w16ProjectionD9Device54_right : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem root_w16ProjectionD9Device54_right : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w16ProjectionD9Device54_right : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_w16ProjectionD9Device54_right := by decide +kernel
private theorem rl_w16ProjectionD9Device54_right : buildRInf 3 150 200 1 = rIL_w16ProjectionD9Device54_right := by decide +kernel
private theorem w16ProjectionD9Device54_right_0 : pluckerChunk 75 23 23 9 98 3 12 cML_w16ProjectionD9Device54_right rIL_w16ProjectionD9Device54_right 150 26 95 0 0 = (101398, 614068) := by decide +kernel
private theorem w16ProjectionD9Device54_right_1 : pluckerChunk 75 23 23 9 98 3 12 cML_w16ProjectionD9Device54_right rIL_w16ProjectionD9Device54_right 150 26 69 101398 614068 = (274908, 3890276) := by decide +kernel
private theorem w16ProjectionD9Device54_right_2 : pluckerChunk 75 23 23 9 98 3 12 cML_w16ProjectionD9Device54_right rIL_w16ProjectionD9Device54_right 150 26 43 274908 3890276 = (347814, 7019225) := by decide +kernel
private theorem w16ProjectionD9Device54_right_3 : pluckerChunk 75 23 23 9 98 3 12 cML_w16ProjectionD9Device54_right rIL_w16ProjectionD9Device54_right 150 26 17 347814 7019225 = (351887, 7274663) := by decide +kernel
private theorem w16ProjectionD9Device54_right_4 : pluckerChunk 75 23 23 9 98 3 12 cML_w16ProjectionD9Device54_right rIL_w16ProjectionD9Device54_right 150 17 0 351887 7274663 = (351887, 7274663) := by decide +kernel
private theorem w16ProjectionD9Device54_right : pluckerUGFast 75 23 23 9 98 3 = (351887, 7274663) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device54_right root_w16ProjectionD9Device54_right cm_w16ProjectionD9Device54_right rl_w16ProjectionD9Device54_right
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device54_right_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device54_right_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device54_right_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device54_right_3]
  exact w16ProjectionD9Device54_right_4
private def cML_w16ProjectionD9Device54_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w16ProjectionD9Device54_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144]
private theorem cMF_w16ProjectionD9Device54_left : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem root_w16ProjectionD9Device54_left : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w16ProjectionD9Device54_left : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_w16ProjectionD9Device54_left := by decide +kernel
private theorem rl_w16ProjectionD9Device54_left : buildRInf 0 150 200 1 = rIL_w16ProjectionD9Device54_left := by decide +kernel
private theorem w16ProjectionD9Device54_left_0 : pluckerChunk 75 23 23 9 98 0 12 cML_w16ProjectionD9Device54_left rIL_w16ProjectionD9Device54_left 150 26 95 0 0 = (106565, 315159) := by decide +kernel
private theorem w16ProjectionD9Device54_left_1 : pluckerChunk 75 23 23 9 98 0 12 cML_w16ProjectionD9Device54_left rIL_w16ProjectionD9Device54_left 150 26 69 106565 315159 = (303192, 2921390) := by decide +kernel
private theorem w16ProjectionD9Device54_left_2 : pluckerChunk 75 23 23 9 98 0 12 cML_w16ProjectionD9Device54_left rIL_w16ProjectionD9Device54_left 150 26 43 303192 2921390 = (402074, 6560077) := by decide +kernel
private theorem w16ProjectionD9Device54_left_3 : pluckerChunk 75 23 23 9 98 0 12 cML_w16ProjectionD9Device54_left rIL_w16ProjectionD9Device54_left 150 26 17 402074 6560077 = (415994, 7357614) := by decide +kernel
private theorem w16ProjectionD9Device54_left_4 : pluckerChunk 75 23 23 9 98 0 12 cML_w16ProjectionD9Device54_left rIL_w16ProjectionD9Device54_left 150 17 0 415994 7357614 = (415994, 7357614) := by decide +kernel
private theorem w16ProjectionD9Device54_left : pluckerUGFast 75 23 23 9 98 0 = (415994, 7357614) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device54_left root_w16ProjectionD9Device54_left cm_w16ProjectionD9Device54_left rl_w16ProjectionD9Device54_left
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device54_left_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device54_left_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device54_left_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device54_left_3]
  exact w16ProjectionD9Device54_left_4
theorem w16ProjectionD9Device54_ok : proved 2601 2750 w16ProjectionD9Device54 := by
  change skewCheck 2601 2750 229 0 ⟨55,75,23,23,9,3,51⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device54_count w16ProjectionD9Device54_rank w16ProjectionD9Device54_left w16ProjectionD9Device54_right (by decide +kernel)

def w16ProjectionD9Device55 : Device := ⟨⟨46,63,18,18,7,3,77⟩, 229, 0⟩
private theorem w16ProjectionD9Device55_count : triStatsFast 63 18 18 7 = (5280, 189256, 59732) := by decide +kernel
private theorem w16ProjectionD9Device55_rank_0 : triRankChunk 46 18 18 7 64 0 0 = 72280 := by decide +kernel
private theorem w16ProjectionD9Device55_rank : triRankFastB 46 63 18 18 7 = 72280 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device55_rank_0
private def cML_w16ProjectionD9Device55_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w16ProjectionD9Device55_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92]
private theorem cMF_w16ProjectionD9Device55_right : cFastB 18 18 7 81 18 18 = 96 := by decide +kernel
private theorem root_w16ProjectionD9Device55_right : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w16ProjectionD9Device55_right : buildCMid 18 18 7 81 (nmin (63 + 1) 18) 0 = cML_w16ProjectionD9Device55_right := by decide +kernel
private theorem rl_w16ProjectionD9Device55_right : buildRInf 3 96 200 1 = rIL_w16ProjectionD9Device55_right := by decide +kernel
private theorem w16ProjectionD9Device55_right_0 : pluckerChunk 63 18 18 7 81 3 9 cML_w16ProjectionD9Device55_right rIL_w16ProjectionD9Device55_right 96 26 73 0 0 = (67695, 476476) := by decide +kernel
private theorem w16ProjectionD9Device55_right_1 : pluckerChunk 63 18 18 7 81 3 9 cML_w16ProjectionD9Device55_right rIL_w16ProjectionD9Device55_right 96 26 47 67695 476476 = (142180, 2214592) := by decide +kernel
private theorem w16ProjectionD9Device55_right_2 : pluckerChunk 63 18 18 7 81 3 9 cML_w16ProjectionD9Device55_right rIL_w16ProjectionD9Device55_right 96 26 21 142180 2214592 = (156428, 2848272) := by decide +kernel
private theorem w16ProjectionD9Device55_right_3 : pluckerChunk 63 18 18 7 81 3 9 cML_w16ProjectionD9Device55_right rIL_w16ProjectionD9Device55_right 96 21 0 156428 2848272 = (156428, 2848272) := by decide +kernel
private theorem w16ProjectionD9Device55_right : pluckerUGFast 63 18 18 7 81 3 = (156428, 2848272) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device55_right root_w16ProjectionD9Device55_right cm_w16ProjectionD9Device55_right rl_w16ProjectionD9Device55_right
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device55_right_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device55_right_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device55_right_2]
  exact w16ProjectionD9Device55_right_3
private def cML_w16ProjectionD9Device55_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w16ProjectionD9Device55_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_w16ProjectionD9Device55_left : cFastB 18 18 7 81 18 18 = 96 := by decide +kernel
private theorem root_w16ProjectionD9Device55_left : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w16ProjectionD9Device55_left : buildCMid 18 18 7 81 (nmin (63 + 1) 18) 0 = cML_w16ProjectionD9Device55_left := by decide +kernel
private theorem rl_w16ProjectionD9Device55_left : buildRInf 0 96 200 1 = rIL_w16ProjectionD9Device55_left := by decide +kernel
private theorem w16ProjectionD9Device55_left_0 : pluckerChunk 63 18 18 7 81 0 9 cML_w16ProjectionD9Device55_left rIL_w16ProjectionD9Device55_left 96 26 73 0 0 = (72686, 253975) := by decide +kernel
private theorem w16ProjectionD9Device55_left_1 : pluckerChunk 63 18 18 7 81 0 9 cML_w16ProjectionD9Device55_left rIL_w16ProjectionD9Device55_left 96 26 47 72686 253975 = (162487, 1823533) := by decide +kernel
private theorem w16ProjectionD9Device55_left_2 : pluckerChunk 63 18 18 7 81 0 9 cML_w16ProjectionD9Device55_left rIL_w16ProjectionD9Device55_left 96 26 21 162487 1823533 = (189025, 2884003) := by decide +kernel
private theorem w16ProjectionD9Device55_left_3 : pluckerChunk 63 18 18 7 81 0 9 cML_w16ProjectionD9Device55_left rIL_w16ProjectionD9Device55_left 96 21 0 189025 2884003 = (189097, 2888295) := by decide +kernel
private theorem w16ProjectionD9Device55_left : pluckerUGFast 63 18 18 7 81 0 = (189097, 2888295) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device55_left root_w16ProjectionD9Device55_left cm_w16ProjectionD9Device55_left rl_w16ProjectionD9Device55_left
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device55_left_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device55_left_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device55_left_2]
  exact w16ProjectionD9Device55_left_3
theorem w16ProjectionD9Device55_ok : proved 2601 2750 w16ProjectionD9Device55 := by
  change skewCheck 2601 2750 229 0 ⟨46,63,18,18,7,3,77⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device55_count w16ProjectionD9Device55_rank w16ProjectionD9Device55_left w16ProjectionD9Device55_right (by decide +kernel)

def w16ProjectionD9Device56 : Device := ⟨⟨38,52,15,15,6,1,75⟩, 229, 0⟩
private theorem w16ProjectionD9Device56_count : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel
private theorem w16ProjectionD9Device56_rank_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
private theorem w16ProjectionD9Device56_rank : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device56_rank_0
private def cML_w16ProjectionD9Device56_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w16ProjectionD9Device56_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_w16ProjectionD9Device56_right : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_w16ProjectionD9Device56_right : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w16ProjectionD9Device56_right : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_w16ProjectionD9Device56_right := by decide +kernel
private theorem rl_w16ProjectionD9Device56_right : buildRInf 1 70 200 1 = rIL_w16ProjectionD9Device56_right := by decide +kernel
private theorem w16ProjectionD9Device56_right_0 : pluckerChunk 52 15 15 6 67 1 8 cML_w16ProjectionD9Device56_right rIL_w16ProjectionD9Device56_right 70 26 56 0 0 = (46278, 253471) := by decide +kernel
private theorem w16ProjectionD9Device56_right_1 : pluckerChunk 52 15 15 6 67 1 8 cML_w16ProjectionD9Device56_right rIL_w16ProjectionD9Device56_right 70 26 30 46278 253471 = (84133, 1085146) := by decide +kernel
private theorem w16ProjectionD9Device56_right_2 : pluckerChunk 52 15 15 6 67 1 8 cML_w16ProjectionD9Device56_right rIL_w16ProjectionD9Device56_right 70 26 4 84133 1085146 = (86716, 1191345) := by decide +kernel
private theorem w16ProjectionD9Device56_right_3 : pluckerChunk 52 15 15 6 67 1 8 cML_w16ProjectionD9Device56_right rIL_w16ProjectionD9Device56_right 70 4 0 86716 1191345 = (86716, 1191345) := by decide +kernel
private theorem w16ProjectionD9Device56_right : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device56_right root_w16ProjectionD9Device56_right cm_w16ProjectionD9Device56_right rl_w16ProjectionD9Device56_right
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device56_right_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device56_right_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device56_right_2]
  exact w16ProjectionD9Device56_right_3
private def cML_w16ProjectionD9Device56_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w16ProjectionD9Device56_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_w16ProjectionD9Device56_left : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_w16ProjectionD9Device56_left : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w16ProjectionD9Device56_left : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_w16ProjectionD9Device56_left := by decide +kernel
private theorem rl_w16ProjectionD9Device56_left : buildRInf 0 70 200 1 = rIL_w16ProjectionD9Device56_left := by decide +kernel
private theorem w16ProjectionD9Device56_left_0 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD9Device56_left rIL_w16ProjectionD9Device56_left 70 26 56 0 0 = (47930, 196465) := by decide +kernel
private theorem w16ProjectionD9Device56_left_1 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD9Device56_left rIL_w16ProjectionD9Device56_left 70 26 30 47930 196465 = (90117, 1032963) := by decide +kernel
private theorem w16ProjectionD9Device56_left_2 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD9Device56_left rIL_w16ProjectionD9Device56_left 70 26 4 90117 1032963 = (94281, 1196578) := by decide +kernel
private theorem w16ProjectionD9Device56_left_3 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD9Device56_left rIL_w16ProjectionD9Device56_left 70 4 0 94281 1196578 = (94281, 1196578) := by decide +kernel
private theorem w16ProjectionD9Device56_left : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device56_left root_w16ProjectionD9Device56_left cm_w16ProjectionD9Device56_left rl_w16ProjectionD9Device56_left
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device56_left_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device56_left_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device56_left_2]
  exact w16ProjectionD9Device56_left_3
theorem w16ProjectionD9Device56_ok : proved 2601 2750 w16ProjectionD9Device56 := by
  change skewCheck 2601 2750 229 0 ⟨38,52,15,15,6,1,75⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device56_count w16ProjectionD9Device56_rank w16ProjectionD9Device56_left w16ProjectionD9Device56_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD9Device57 : Device := ⟨⟨36,49,14,14,5,0,69⟩, 229, 0⟩
private theorem w16ProjectionD9Device57_count : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem w16ProjectionD9Device57_rank_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem w16ProjectionD9Device57_rank : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device57_rank_0
private def cML_w16ProjectionD9Device57_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w16ProjectionD9Device57_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w16ProjectionD9Device57_right : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_w16ProjectionD9Device57_right : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w16ProjectionD9Device57_right : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_w16ProjectionD9Device57_right := by decide +kernel
private theorem rl_w16ProjectionD9Device57_right : buildRInf 0 60 200 1 = rIL_w16ProjectionD9Device57_right := by decide +kernel
private theorem w16ProjectionD9Device57_right_0 : pluckerChunk 49 14 14 5 63 0 7 cML_w16ProjectionD9Device57_right rIL_w16ProjectionD9Device57_right 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem w16ProjectionD9Device57_right_1 : pluckerChunk 49 14 14 5 63 0 7 cML_w16ProjectionD9Device57_right rIL_w16ProjectionD9Device57_right 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem w16ProjectionD9Device57_right_2 : pluckerChunk 49 14 14 5 63 0 7 cML_w16ProjectionD9Device57_right rIL_w16ProjectionD9Device57_right 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem w16ProjectionD9Device57_right : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device57_right root_w16ProjectionD9Device57_right cm_w16ProjectionD9Device57_right rl_w16ProjectionD9Device57_right
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device57_right_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device57_right_1]
  exact w16ProjectionD9Device57_right_2
private def cML_w16ProjectionD9Device57_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w16ProjectionD9Device57_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w16ProjectionD9Device57_left : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_w16ProjectionD9Device57_left : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w16ProjectionD9Device57_left : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_w16ProjectionD9Device57_left := by decide +kernel
private theorem rl_w16ProjectionD9Device57_left : buildRInf 0 60 200 1 = rIL_w16ProjectionD9Device57_left := by decide +kernel
private theorem w16ProjectionD9Device57_left_0 : pluckerChunk 49 14 14 5 63 0 7 cML_w16ProjectionD9Device57_left rIL_w16ProjectionD9Device57_left 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem w16ProjectionD9Device57_left_1 : pluckerChunk 49 14 14 5 63 0 7 cML_w16ProjectionD9Device57_left rIL_w16ProjectionD9Device57_left 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem w16ProjectionD9Device57_left_2 : pluckerChunk 49 14 14 5 63 0 7 cML_w16ProjectionD9Device57_left rIL_w16ProjectionD9Device57_left 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem w16ProjectionD9Device57_left : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device57_left root_w16ProjectionD9Device57_left cm_w16ProjectionD9Device57_left rl_w16ProjectionD9Device57_left
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device57_left_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device57_left_1]
  exact w16ProjectionD9Device57_left_2
theorem w16ProjectionD9Device57_ok : proved 2601 2750 w16ProjectionD9Device57 := by
  change skewCheck 2601 2750 229 0 ⟨36,49,14,14,5,0,69⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device57_count w16ProjectionD9Device57_rank w16ProjectionD9Device57_left w16ProjectionD9Device57_right (by decide +kernel)

def w16ProjectionD9Device58 : Device := ⟨⟨33,45,13,13,5,0,89⟩, 229, 0⟩
private theorem w16ProjectionD9Device58_count : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel
private theorem w16ProjectionD9Device58_rank_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
private theorem w16ProjectionD9Device58_rank : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device58_rank_0
private def cML_w16ProjectionD9Device58_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_w16ProjectionD9Device58_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_w16ProjectionD9Device58_right : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_w16ProjectionD9Device58_right : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_w16ProjectionD9Device58_right : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_w16ProjectionD9Device58_right := by decide +kernel
private theorem rl_w16ProjectionD9Device58_right : buildRInf 0 54 200 1 = rIL_w16ProjectionD9Device58_right := by decide +kernel
private theorem w16ProjectionD9Device58_right_0 : pluckerChunk 45 13 13 5 58 0 7 cML_w16ProjectionD9Device58_right rIL_w16ProjectionD9Device58_right 54 26 45 0 0 = (33396, 156656) := by decide +kernel
private theorem w16ProjectionD9Device58_right_1 : pluckerChunk 45 13 13 5 58 0 7 cML_w16ProjectionD9Device58_right rIL_w16ProjectionD9Device58_right 54 26 19 33396 156656 = (54302, 592623) := by decide +kernel
private theorem w16ProjectionD9Device58_right_2 : pluckerChunk 45 13 13 5 58 0 7 cML_w16ProjectionD9Device58_right rIL_w16ProjectionD9Device58_right 54 19 0 54302 592623 = (54628, 605457) := by decide +kernel
private theorem w16ProjectionD9Device58_right : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device58_right root_w16ProjectionD9Device58_right cm_w16ProjectionD9Device58_right rl_w16ProjectionD9Device58_right
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device58_right_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device58_right_1]
  exact w16ProjectionD9Device58_right_2
private def cML_w16ProjectionD9Device58_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_w16ProjectionD9Device58_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_w16ProjectionD9Device58_left : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_w16ProjectionD9Device58_left : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_w16ProjectionD9Device58_left : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_w16ProjectionD9Device58_left := by decide +kernel
private theorem rl_w16ProjectionD9Device58_left : buildRInf 0 54 200 1 = rIL_w16ProjectionD9Device58_left := by decide +kernel
private theorem w16ProjectionD9Device58_left_0 : pluckerChunk 45 13 13 5 58 0 7 cML_w16ProjectionD9Device58_left rIL_w16ProjectionD9Device58_left 54 26 45 0 0 = (33396, 156656) := by decide +kernel
private theorem w16ProjectionD9Device58_left_1 : pluckerChunk 45 13 13 5 58 0 7 cML_w16ProjectionD9Device58_left rIL_w16ProjectionD9Device58_left 54 26 19 33396 156656 = (54302, 592623) := by decide +kernel
private theorem w16ProjectionD9Device58_left_2 : pluckerChunk 45 13 13 5 58 0 7 cML_w16ProjectionD9Device58_left rIL_w16ProjectionD9Device58_left 54 19 0 54302 592623 = (54628, 605457) := by decide +kernel
private theorem w16ProjectionD9Device58_left : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device58_left root_w16ProjectionD9Device58_left cm_w16ProjectionD9Device58_left rl_w16ProjectionD9Device58_left
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device58_left_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device58_left_1]
  exact w16ProjectionD9Device58_left_2
theorem w16ProjectionD9Device58_ok : proved 2601 2750 w16ProjectionD9Device58 := by
  change skewCheck 2601 2750 229 0 ⟨33,45,13,13,5,0,89⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device58_count w16ProjectionD9Device58_rank w16ProjectionD9Device58_left w16ProjectionD9Device58_right (by decide +kernel)

def w16ProjectionD9Device59 : Device := ⟨⟨62,85,24,24,9,16,280⟩, 229, 0⟩
private theorem w16ProjectionD9Device59_count : triStatsFast 85 24 24 9 = (11840, 571880, 178430) := by decide +kernel
private theorem w16ProjectionD9Device59_rank_0 : triRankChunk 62 24 24 9 70 16 0 = 178905 := by decide +kernel
private theorem w16ProjectionD9Device59_rank_1 : triRankChunk 62 24 24 9 16 0 178905 = 217615 := by decide +kernel
private theorem w16ProjectionD9Device59_rank : triRankFastB 62 85 24 24 9 = 217615 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device59_rank_0]
  exact w16ProjectionD9Device59_rank_1
private def cML_w16ProjectionD9Device59_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_w16ProjectionD9Device59_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem cMF_w16ProjectionD9Device59_right : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem root_w16ProjectionD9Device59_right : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_w16ProjectionD9Device59_right : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_w16ProjectionD9Device59_right := by decide +kernel
private theorem rl_w16ProjectionD9Device59_right : buildRInf 16 160 200 1 = rIL_w16ProjectionD9Device59_right := by decide +kernel
private theorem w16ProjectionD9Device59_right_0 : pluckerChunk 85 24 24 9 109 16 12 cML_w16ProjectionD9Device59_right rIL_w16ProjectionD9Device59_right 160 26 107 0 0 = (97407, 1853930) := by decide +kernel
private theorem w16ProjectionD9Device59_right_1 : pluckerChunk 85 24 24 9 109 16 12 cML_w16ProjectionD9Device59_right rIL_w16ProjectionD9Device59_right 160 26 81 97407 1853930 = (262689, 7319884) := by decide +kernel
private theorem w16ProjectionD9Device59_right_2 : pluckerChunk 85 24 24 9 109 16 12 cML_w16ProjectionD9Device59_right rIL_w16ProjectionD9Device59_right 160 26 55 262689 7319884 = (320221, 10592118) := by decide +kernel
private theorem w16ProjectionD9Device59_right_3 : pluckerChunk 85 24 24 9 109 16 12 cML_w16ProjectionD9Device59_right rIL_w16ProjectionD9Device59_right 160 26 29 320221 10592118 = (320797, 10637052) := by decide +kernel
private theorem w16ProjectionD9Device59_right_4 : pluckerChunk 85 24 24 9 109 16 12 cML_w16ProjectionD9Device59_right rIL_w16ProjectionD9Device59_right 160 26 3 320797 10637052 = (320797, 10637052) := by decide +kernel
private theorem w16ProjectionD9Device59_right_5 : pluckerChunk 85 24 24 9 109 16 12 cML_w16ProjectionD9Device59_right rIL_w16ProjectionD9Device59_right 160 3 0 320797 10637052 = (320797, 10637052) := by decide +kernel
private theorem w16ProjectionD9Device59_right : pluckerUGFast 85 24 24 9 109 16 = (320797, 10637052) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device59_right root_w16ProjectionD9Device59_right cm_w16ProjectionD9Device59_right rl_w16ProjectionD9Device59_right
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device59_right_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device59_right_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device59_right_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device59_right_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device59_right_4]
  exact w16ProjectionD9Device59_right_5
private def cML_w16ProjectionD9Device59_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_w16ProjectionD9Device59_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156]
private theorem cMF_w16ProjectionD9Device59_left : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem root_w16ProjectionD9Device59_left : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_w16ProjectionD9Device59_left : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_w16ProjectionD9Device59_left := by decide +kernel
private theorem rl_w16ProjectionD9Device59_left : buildRInf 0 160 200 1 = rIL_w16ProjectionD9Device59_left := by decide +kernel
private theorem w16ProjectionD9Device59_left_0 : pluckerChunk 85 24 24 9 109 0 12 cML_w16ProjectionD9Device59_left rIL_w16ProjectionD9Device59_left 160 26 107 0 0 = (124545, 363969) := by decide +kernel
private theorem w16ProjectionD9Device59_left_1 : pluckerChunk 85 24 24 9 109 0 12 cML_w16ProjectionD9Device59_left rIL_w16ProjectionD9Device59_left 160 26 81 124545 363969 = (376946, 3571014) := by decide +kernel
private theorem w16ProjectionD9Device59_left_2 : pluckerChunk 85 24 24 9 109 0 12 cML_w16ProjectionD9Device59_left rIL_w16ProjectionD9Device59_left 160 26 55 376946 3571014 = (526238, 9013906) := by decide +kernel
private theorem w16ProjectionD9Device59_left_3 : pluckerChunk 85 24 24 9 109 0 12 cML_w16ProjectionD9Device59_left rIL_w16ProjectionD9Device59_left 160 26 29 526238 9013906 = (570670, 11649570) := by decide +kernel
private theorem w16ProjectionD9Device59_left_4 : pluckerChunk 85 24 24 9 109 0 12 cML_w16ProjectionD9Device59_left rIL_w16ProjectionD9Device59_left 160 26 3 570670 11649570 = (570966, 11673088) := by decide +kernel
private theorem w16ProjectionD9Device59_left_5 : pluckerChunk 85 24 24 9 109 0 12 cML_w16ProjectionD9Device59_left rIL_w16ProjectionD9Device59_left 160 3 0 570966 11673088 = (570966, 11673088) := by decide +kernel
private theorem w16ProjectionD9Device59_left : pluckerUGFast 85 24 24 9 109 0 = (570966, 11673088) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device59_left root_w16ProjectionD9Device59_left cm_w16ProjectionD9Device59_left rl_w16ProjectionD9Device59_left
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device59_left_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device59_left_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device59_left_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device59_left_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device59_left_4]
  exact w16ProjectionD9Device59_left_5
theorem w16ProjectionD9Device59_ok : proved 2601 2750 w16ProjectionD9Device59 := by
  change skewCheck 2601 2750 229 0 ⟨62,85,24,24,9,16,280⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device59_count w16ProjectionD9Device59_rank w16ProjectionD9Device59_left w16ProjectionD9Device59_right (by decide +kernel)

def w16ProjectionD9Device60 : Device := ⟨⟨46,63,18,18,7,2,62⟩, 229, 0⟩
private theorem w16ProjectionD9Device60_count : triStatsFast 63 18 18 7 = (5280, 189256, 59732) := by decide +kernel
private theorem w16ProjectionD9Device60_rank_0 : triRankChunk 46 18 18 7 64 0 0 = 72280 := by decide +kernel
private theorem w16ProjectionD9Device60_rank : triRankFastB 46 63 18 18 7 = 72280 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device60_rank_0
private def cML_w16ProjectionD9Device60_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w16ProjectionD9Device60_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91]
private theorem cMF_w16ProjectionD9Device60_right : cFastB 18 18 7 81 18 18 = 96 := by decide +kernel
private theorem root_w16ProjectionD9Device60_right : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w16ProjectionD9Device60_right : buildCMid 18 18 7 81 (nmin (63 + 1) 18) 0 = cML_w16ProjectionD9Device60_right := by decide +kernel
private theorem rl_w16ProjectionD9Device60_right : buildRInf 2 96 200 1 = rIL_w16ProjectionD9Device60_right := by decide +kernel
private theorem w16ProjectionD9Device60_right_0 : pluckerChunk 63 18 18 7 81 2 9 cML_w16ProjectionD9Device60_right rIL_w16ProjectionD9Device60_right 96 26 73 0 0 = (69307, 408332) := by decide +kernel
private theorem w16ProjectionD9Device60_right_1 : pluckerChunk 63 18 18 7 81 2 9 cML_w16ProjectionD9Device60_right rIL_w16ProjectionD9Device60_right 96 26 47 69307 408332 = (148110, 2116372) := by decide +kernel
private theorem w16ProjectionD9Device60_right_2 : pluckerChunk 63 18 18 7 81 2 9 cML_w16ProjectionD9Device60_right rIL_w16ProjectionD9Device60_right 96 26 21 148110 2116372 = (165441, 2865307) := by decide +kernel
private theorem w16ProjectionD9Device60_right_3 : pluckerChunk 63 18 18 7 81 2 9 cML_w16ProjectionD9Device60_right rIL_w16ProjectionD9Device60_right 96 21 0 165441 2865307 = (165441, 2865307) := by decide +kernel
private theorem w16ProjectionD9Device60_right : pluckerUGFast 63 18 18 7 81 2 = (165441, 2865307) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device60_right root_w16ProjectionD9Device60_right cm_w16ProjectionD9Device60_right rl_w16ProjectionD9Device60_right
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device60_right_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device60_right_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device60_right_2]
  exact w16ProjectionD9Device60_right_3
private def cML_w16ProjectionD9Device60_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w16ProjectionD9Device60_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_w16ProjectionD9Device60_left : cFastB 18 18 7 81 18 18 = 96 := by decide +kernel
private theorem root_w16ProjectionD9Device60_left : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w16ProjectionD9Device60_left : buildCMid 18 18 7 81 (nmin (63 + 1) 18) 0 = cML_w16ProjectionD9Device60_left := by decide +kernel
private theorem rl_w16ProjectionD9Device60_left : buildRInf 0 96 200 1 = rIL_w16ProjectionD9Device60_left := by decide +kernel
private theorem w16ProjectionD9Device60_left_0 : pluckerChunk 63 18 18 7 81 0 9 cML_w16ProjectionD9Device60_left rIL_w16ProjectionD9Device60_left 96 26 73 0 0 = (72686, 253975) := by decide +kernel
private theorem w16ProjectionD9Device60_left_1 : pluckerChunk 63 18 18 7 81 0 9 cML_w16ProjectionD9Device60_left rIL_w16ProjectionD9Device60_left 96 26 47 72686 253975 = (162487, 1823533) := by decide +kernel
private theorem w16ProjectionD9Device60_left_2 : pluckerChunk 63 18 18 7 81 0 9 cML_w16ProjectionD9Device60_left rIL_w16ProjectionD9Device60_left 96 26 21 162487 1823533 = (189025, 2884003) := by decide +kernel
private theorem w16ProjectionD9Device60_left_3 : pluckerChunk 63 18 18 7 81 0 9 cML_w16ProjectionD9Device60_left rIL_w16ProjectionD9Device60_left 96 21 0 189025 2884003 = (189097, 2888295) := by decide +kernel
private theorem w16ProjectionD9Device60_left : pluckerUGFast 63 18 18 7 81 0 = (189097, 2888295) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device60_left root_w16ProjectionD9Device60_left cm_w16ProjectionD9Device60_left rl_w16ProjectionD9Device60_left
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device60_left_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device60_left_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device60_left_2]
  exact w16ProjectionD9Device60_left_3
theorem w16ProjectionD9Device60_ok : proved 2601 2750 w16ProjectionD9Device60 := by
  change skewCheck 2601 2750 229 0 ⟨46,63,18,18,7,2,62⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device60_count w16ProjectionD9Device60_rank w16ProjectionD9Device60_left w16ProjectionD9Device60_right (by decide +kernel)

def w16ProjectionD9Device61 : Device := ⟨⟨54,74,21,21,8,9,145⟩, 229, 0⟩
private theorem w16ProjectionD9Device61_count : triStatsFast 74 21 21 8 = (8127, 341922, 107214) := by decide +kernel
private theorem w16ProjectionD9Device61_rank_0 : triRankChunk 54 21 21 8 70 5 0 = 128526 := by decide +kernel
private theorem w16ProjectionD9Device61_rank_1 : triRankChunk 54 21 21 8 5 0 128526 = 130311 := by decide +kernel
private theorem w16ProjectionD9Device61_rank : triRankFastB 54 74 21 21 8 = 130311 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device61_rank_0]
  exact w16ProjectionD9Device61_rank_1
private def cML_w16ProjectionD9Device61_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w16ProjectionD9Device61_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121]
private theorem cMF_w16ProjectionD9Device61_right : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_w16ProjectionD9Device61_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device61_right : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_w16ProjectionD9Device61_right := by decide +kernel
private theorem rl_w16ProjectionD9Device61_right : buildRInf 9 126 200 1 = rIL_w16ProjectionD9Device61_right := by decide +kernel
private theorem w16ProjectionD9Device61_right_0 : pluckerChunk 74 21 21 8 95 9 11 cML_w16ProjectionD9Device61_right rIL_w16ProjectionD9Device61_right 126 26 90 0 0 = (84331, 1059939) := by decide +kernel
private theorem w16ProjectionD9Device61_right_1 : pluckerChunk 74 21 21 8 95 9 11 cML_w16ProjectionD9Device61_right rIL_w16ProjectionD9Device61_right 126 26 64 84331 1059939 = (197977, 4284316) := by decide +kernel
private theorem w16ProjectionD9Device61_right_2 : pluckerChunk 74 21 21 8 95 9 11 cML_w16ProjectionD9Device61_right rIL_w16ProjectionD9Device61_right 126 26 38 197977 4284316 = (228227, 5823822) := by decide +kernel
private theorem w16ProjectionD9Device61_right_3 : pluckerChunk 74 21 21 8 95 9 11 cML_w16ProjectionD9Device61_right rIL_w16ProjectionD9Device61_right 126 26 12 228227 5823822 = (228227, 5823822) := by decide +kernel
private theorem w16ProjectionD9Device61_right_4 : pluckerChunk 74 21 21 8 95 9 11 cML_w16ProjectionD9Device61_right rIL_w16ProjectionD9Device61_right 126 12 0 228227 5823822 = (228227, 5823822) := by decide +kernel
private theorem w16ProjectionD9Device61_right : pluckerUGFast 74 21 21 8 95 9 = (228227, 5823822) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device61_right root_w16ProjectionD9Device61_right cm_w16ProjectionD9Device61_right rl_w16ProjectionD9Device61_right
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device61_right_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device61_right_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device61_right_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device61_right_3]
  exact w16ProjectionD9Device61_right_4
private def cML_w16ProjectionD9Device61_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w16ProjectionD9Device61_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_w16ProjectionD9Device61_left : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_w16ProjectionD9Device61_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device61_left : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_w16ProjectionD9Device61_left := by decide +kernel
private theorem rl_w16ProjectionD9Device61_left : buildRInf 0 126 200 1 = rIL_w16ProjectionD9Device61_left := by decide +kernel
private theorem w16ProjectionD9Device61_left_0 : pluckerChunk 74 21 21 8 95 0 11 cML_w16ProjectionD9Device61_left rIL_w16ProjectionD9Device61_left 126 26 90 0 0 = (99223, 309542) := by decide +kernel
private theorem w16ProjectionD9Device61_left_1 : pluckerChunk 74 21 21 8 95 0 11 cML_w16ProjectionD9Device61_left rIL_w16ProjectionD9Device61_left 126 26 64 99223 309542 = (258133, 2692183) := by decide +kernel
private theorem w16ProjectionD9Device61_left_2 : pluckerChunk 74 21 21 8 95 0 11 cML_w16ProjectionD9Device61_left rIL_w16ProjectionD9Device61_left 126 26 38 258133 2692183 = (333466, 5626685) := by decide +kernel
private theorem w16ProjectionD9Device61_left_3 : pluckerChunk 74 21 21 8 95 0 11 cML_w16ProjectionD9Device61_left rIL_w16ProjectionD9Device61_left 126 26 12 333466 5626685 = (341491, 6099219) := by decide +kernel
private theorem w16ProjectionD9Device61_left_4 : pluckerChunk 74 21 21 8 95 0 11 cML_w16ProjectionD9Device61_left rIL_w16ProjectionD9Device61_left 126 12 0 341491 6099219 = (341491, 6099219) := by decide +kernel
private theorem w16ProjectionD9Device61_left : pluckerUGFast 74 21 21 8 95 0 = (341491, 6099219) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device61_left root_w16ProjectionD9Device61_left cm_w16ProjectionD9Device61_left rl_w16ProjectionD9Device61_left
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device61_left_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device61_left_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device61_left_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device61_left_3]
  exact w16ProjectionD9Device61_left_4
theorem w16ProjectionD9Device61_ok : proved 2601 2750 w16ProjectionD9Device61 := by
  change skewCheck 2601 2750 229 0 ⟨54,74,21,21,8,9,145⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device61_count w16ProjectionD9Device61_rank w16ProjectionD9Device61_left w16ProjectionD9Device61_right (by decide +kernel)

def w16ProjectionD9Device62 : Device := ⟨⟨36,49,15,15,6,1,120⟩, 139, 0⟩
private theorem w16ProjectionD9Device62_count : triStatsFast 49 15 15 6 = (2975, 83615, 28000) := by decide +kernel
private theorem w16ProjectionD9Device62_rank_0 : triRankChunk 36 15 15 6 50 0 0 = 31933 := by decide +kernel
private theorem w16ProjectionD9Device62_rank : triRankFastB 36 49 15 15 6 = 31933 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device62_rank_0
private def cML_w16ProjectionD9Device62_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w16ProjectionD9Device62_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_w16ProjectionD9Device62_right : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem root_w16ProjectionD9Device62_right : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w16ProjectionD9Device62_right : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_w16ProjectionD9Device62_right := by decide +kernel
private theorem rl_w16ProjectionD9Device62_right : buildRInf 1 70 200 1 = rIL_w16ProjectionD9Device62_right := by decide +kernel
private theorem w16ProjectionD9Device62_right_0 : pluckerChunk 49 15 15 6 64 1 8 cML_w16ProjectionD9Device62_right rIL_w16ProjectionD9Device62_right 70 26 53 0 0 = (42855, 233986) := by decide +kernel
private theorem w16ProjectionD9Device62_right_1 : pluckerChunk 49 15 15 6 64 1 8 cML_w16ProjectionD9Device62_right rIL_w16ProjectionD9Device62_right 70 26 27 42855 233986 = (75265, 931360) := by decide +kernel
private theorem w16ProjectionD9Device62_right_2 : pluckerChunk 49 15 15 6 64 1 8 cML_w16ProjectionD9Device62_right rIL_w16ProjectionD9Device62_right 70 26 1 75265 931360 = (76510, 981611) := by decide +kernel
private theorem w16ProjectionD9Device62_right_3 : pluckerChunk 49 15 15 6 64 1 8 cML_w16ProjectionD9Device62_right rIL_w16ProjectionD9Device62_right 70 1 0 76510 981611 = (76510, 981611) := by decide +kernel
private theorem w16ProjectionD9Device62_right : pluckerUGFast 49 15 15 6 64 1 = (76510, 981611) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device62_right root_w16ProjectionD9Device62_right cm_w16ProjectionD9Device62_right rl_w16ProjectionD9Device62_right
  rw [show 15 + 64 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device62_right_0]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device62_right_1]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device62_right_2]
  exact w16ProjectionD9Device62_right_3
private def cML_w16ProjectionD9Device62_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w16ProjectionD9Device62_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_w16ProjectionD9Device62_left : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem root_w16ProjectionD9Device62_left : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w16ProjectionD9Device62_left : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_w16ProjectionD9Device62_left := by decide +kernel
private theorem rl_w16ProjectionD9Device62_left : buildRInf 0 70 200 1 = rIL_w16ProjectionD9Device62_left := by decide +kernel
private theorem w16ProjectionD9Device62_left_0 : pluckerChunk 49 15 15 6 64 0 8 cML_w16ProjectionD9Device62_left rIL_w16ProjectionD9Device62_left 70 26 53 0 0 = (44507, 181936) := by decide +kernel
private theorem w16ProjectionD9Device62_left_1 : pluckerChunk 49 15 15 6 64 0 8 cML_w16ProjectionD9Device62_left rIL_w16ProjectionD9Device62_left 70 26 27 44507 181936 = (81238, 896705) := by decide +kernel
private theorem w16ProjectionD9Device62_left_2 : pluckerChunk 49 15 15 6 64 0 8 cML_w16ProjectionD9Device62_left rIL_w16ProjectionD9Device62_left 70 26 1 81238 896705 = (83574, 986505) := by decide +kernel
private theorem w16ProjectionD9Device62_left_3 : pluckerChunk 49 15 15 6 64 0 8 cML_w16ProjectionD9Device62_left rIL_w16ProjectionD9Device62_left 70 1 0 83574 986505 = (83574, 986505) := by decide +kernel
private theorem w16ProjectionD9Device62_left : pluckerUGFast 49 15 15 6 64 0 = (83574, 986505) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device62_left root_w16ProjectionD9Device62_left cm_w16ProjectionD9Device62_left rl_w16ProjectionD9Device62_left
  rw [show 15 + 64 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device62_left_0]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device62_left_1]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device62_left_2]
  exact w16ProjectionD9Device62_left_3
theorem w16ProjectionD9Device62_ok : proved 2601 2750 w16ProjectionD9Device62 := by
  change skewCheck 2601 2750 139 0 ⟨36,49,15,15,6,1,120⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device62_count w16ProjectionD9Device62_rank w16ProjectionD9Device62_left w16ProjectionD9Device62_right (by decide +kernel)

def w16ProjectionD9Device63 : Device := ⟨⟨46,63,18,18,7,6,172⟩, 229, 0⟩
private theorem w16ProjectionD9Device63_count : triStatsFast 63 18 18 7 = (5280, 189256, 59732) := by decide +kernel
private theorem w16ProjectionD9Device63_rank_0 : triRankChunk 46 18 18 7 64 0 0 = 72280 := by decide +kernel
private theorem w16ProjectionD9Device63_rank : triRankFastB 46 63 18 18 7 = 72280 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device63_rank_0
private def cML_w16ProjectionD9Device63_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w16ProjectionD9Device63_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem cMF_w16ProjectionD9Device63_right : cFastB 18 18 7 81 18 18 = 96 := by decide +kernel
private theorem root_w16ProjectionD9Device63_right : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w16ProjectionD9Device63_right : buildCMid 18 18 7 81 (nmin (63 + 1) 18) 0 = cML_w16ProjectionD9Device63_right := by decide +kernel
private theorem rl_w16ProjectionD9Device63_right : buildRInf 6 96 200 1 = rIL_w16ProjectionD9Device63_right := by decide +kernel
private theorem w16ProjectionD9Device63_right_0 : pluckerChunk 63 18 18 7 81 6 9 cML_w16ProjectionD9Device63_right rIL_w16ProjectionD9Device63_right 96 26 73 0 0 = (63109, 651136) := by decide +kernel
private theorem w16ProjectionD9Device63_right_1 : pluckerChunk 63 18 18 7 81 6 9 cML_w16ProjectionD9Device63_right rIL_w16ProjectionD9Device63_right 96 26 47 63109 651136 = (127433, 2401274) := by decide +kernel
private theorem w16ProjectionD9Device63_right_2 : pluckerChunk 63 18 18 7 81 6 9 cML_w16ProjectionD9Device63_right rIL_w16ProjectionD9Device63_right 96 26 21 127433 2401274 = (135664, 2792294) := by decide +kernel
private theorem w16ProjectionD9Device63_right_3 : pluckerChunk 63 18 18 7 81 6 9 cML_w16ProjectionD9Device63_right rIL_w16ProjectionD9Device63_right 96 21 0 135664 2792294 = (135664, 2792294) := by decide +kernel
private theorem w16ProjectionD9Device63_right : pluckerUGFast 63 18 18 7 81 6 = (135664, 2792294) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device63_right root_w16ProjectionD9Device63_right cm_w16ProjectionD9Device63_right rl_w16ProjectionD9Device63_right
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device63_right_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device63_right_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device63_right_2]
  exact w16ProjectionD9Device63_right_3
private def cML_w16ProjectionD9Device63_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w16ProjectionD9Device63_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_w16ProjectionD9Device63_left : cFastB 18 18 7 81 18 18 = 96 := by decide +kernel
private theorem root_w16ProjectionD9Device63_left : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w16ProjectionD9Device63_left : buildCMid 18 18 7 81 (nmin (63 + 1) 18) 0 = cML_w16ProjectionD9Device63_left := by decide +kernel
private theorem rl_w16ProjectionD9Device63_left : buildRInf 0 96 200 1 = rIL_w16ProjectionD9Device63_left := by decide +kernel
private theorem w16ProjectionD9Device63_left_0 : pluckerChunk 63 18 18 7 81 0 9 cML_w16ProjectionD9Device63_left rIL_w16ProjectionD9Device63_left 96 26 73 0 0 = (72686, 253975) := by decide +kernel
private theorem w16ProjectionD9Device63_left_1 : pluckerChunk 63 18 18 7 81 0 9 cML_w16ProjectionD9Device63_left rIL_w16ProjectionD9Device63_left 96 26 47 72686 253975 = (162487, 1823533) := by decide +kernel
private theorem w16ProjectionD9Device63_left_2 : pluckerChunk 63 18 18 7 81 0 9 cML_w16ProjectionD9Device63_left rIL_w16ProjectionD9Device63_left 96 26 21 162487 1823533 = (189025, 2884003) := by decide +kernel
private theorem w16ProjectionD9Device63_left_3 : pluckerChunk 63 18 18 7 81 0 9 cML_w16ProjectionD9Device63_left rIL_w16ProjectionD9Device63_left 96 21 0 189025 2884003 = (189097, 2888295) := by decide +kernel
private theorem w16ProjectionD9Device63_left : pluckerUGFast 63 18 18 7 81 0 = (189097, 2888295) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device63_left root_w16ProjectionD9Device63_left cm_w16ProjectionD9Device63_left rl_w16ProjectionD9Device63_left
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device63_left_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device63_left_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device63_left_2]
  exact w16ProjectionD9Device63_left_3
theorem w16ProjectionD9Device63_ok : proved 2601 2750 w16ProjectionD9Device63 := by
  change skewCheck 2601 2750 229 0 ⟨46,63,18,18,7,6,172⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device63_count w16ProjectionD9Device63_rank w16ProjectionD9Device63_left w16ProjectionD9Device63_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD9Device64 : Device := ⟨⟨60,82,24,24,9,16,216⟩, 319, 0⟩
private theorem w16ProjectionD9Device64_count : triStatsFast 82 24 24 9 = (11360, 531560, 171005) := by decide +kernel
private theorem w16ProjectionD9Device64_rank_0 : triRankChunk 60 24 24 9 70 13 0 = 179054 := by decide +kernel
private theorem w16ProjectionD9Device64_rank_1 : triRankChunk 60 24 24 9 13 0 179054 = 201774 := by decide +kernel
private theorem w16ProjectionD9Device64_rank : triRankFastB 60 82 24 24 9 = 201774 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device64_rank_0]
  exact w16ProjectionD9Device64_rank_1
private def cML_w16ProjectionD9Device64_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_w16ProjectionD9Device64_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem cMF_w16ProjectionD9Device64_right : cFastB 24 24 9 106 24 24 = 160 := by decide +kernel
private theorem root_w16ProjectionD9Device64_right : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_w16ProjectionD9Device64_right : buildCMid 24 24 9 106 (nmin (82 + 1) 24) 0 = cML_w16ProjectionD9Device64_right := by decide +kernel
private theorem rl_w16ProjectionD9Device64_right : buildRInf 16 160 200 1 = rIL_w16ProjectionD9Device64_right := by decide +kernel
private theorem w16ProjectionD9Device64_right_0 : pluckerChunk 82 24 24 9 106 16 12 cML_w16ProjectionD9Device64_right rIL_w16ProjectionD9Device64_right 160 26 104 0 0 = (92352, 1757921) := by decide +kernel
private theorem w16ProjectionD9Device64_right_1 : pluckerChunk 82 24 24 9 106 16 12 cML_w16ProjectionD9Device64_right rIL_w16ProjectionD9Device64_right 160 26 78 92352 1757921 = (245154, 6796201) := by decide +kernel
private theorem w16ProjectionD9Device64_right_2 : pluckerChunk 82 24 24 9 106 16 12 cML_w16ProjectionD9Device64_right rIL_w16ProjectionD9Device64_right 160 26 52 245154 6796201 = (291092, 9376271) := by decide +kernel
private theorem w16ProjectionD9Device64_right_3 : pluckerChunk 82 24 24 9 106 16 12 cML_w16ProjectionD9Device64_right rIL_w16ProjectionD9Device64_right 160 26 26 291092 9376271 = (291151, 9380912) := by decide +kernel
private theorem w16ProjectionD9Device64_right_4 : pluckerChunk 82 24 24 9 106 16 12 cML_w16ProjectionD9Device64_right rIL_w16ProjectionD9Device64_right 160 26 0 291151 9380912 = (291151, 9380912) := by decide +kernel
private theorem w16ProjectionD9Device64_right : pluckerUGFast 82 24 24 9 106 16 = (291151, 9380912) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device64_right root_w16ProjectionD9Device64_right cm_w16ProjectionD9Device64_right rl_w16ProjectionD9Device64_right
  rw [show 24 + 106 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device64_right_0]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device64_right_1]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device64_right_2]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device64_right_3]
  exact w16ProjectionD9Device64_right_4
private def cML_w16ProjectionD9Device64_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_w16ProjectionD9Device64_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156]
private theorem cMF_w16ProjectionD9Device64_left : cFastB 24 24 9 106 24 24 = 160 := by decide +kernel
private theorem root_w16ProjectionD9Device64_left : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_w16ProjectionD9Device64_left : buildCMid 24 24 9 106 (nmin (82 + 1) 24) 0 = cML_w16ProjectionD9Device64_left := by decide +kernel
private theorem rl_w16ProjectionD9Device64_left : buildRInf 0 160 200 1 = rIL_w16ProjectionD9Device64_left := by decide +kernel
private theorem w16ProjectionD9Device64_left_0 : pluckerChunk 82 24 24 9 106 0 12 cML_w16ProjectionD9Device64_left rIL_w16ProjectionD9Device64_left 160 26 104 0 0 = (119490, 349374) := by decide +kernel
private theorem w16ProjectionD9Device64_left_1 : pluckerChunk 82 24 24 9 106 0 12 cML_w16ProjectionD9Device64_left rIL_w16ProjectionD9Device64_left 160 26 78 119490 349374 = (359411, 3390102) := by decide +kernel
private theorem w16ProjectionD9Device64_left_2 : pluckerChunk 82 24 24 9 106 0 12 cML_w16ProjectionD9Device64_left rIL_w16ProjectionD9Device64_left 160 26 52 359411 3390102 = (496223, 8357350) := by decide +kernel
private theorem w16ProjectionD9Device64_left_3 : pluckerChunk 82 24 24 9 106 0 12 cML_w16ProjectionD9Device64_left rIL_w16ProjectionD9Device64_left 160 26 26 496223 8357350 = (530661, 10372930) := by decide +kernel
private theorem w16ProjectionD9Device64_left_4 : pluckerChunk 82 24 24 9 106 0 12 cML_w16ProjectionD9Device64_left rIL_w16ProjectionD9Device64_left 160 26 0 530661 10372930 = (530685, 10374846) := by decide +kernel
private theorem w16ProjectionD9Device64_left : pluckerUGFast 82 24 24 9 106 0 = (530685, 10374846) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device64_left root_w16ProjectionD9Device64_left cm_w16ProjectionD9Device64_left rl_w16ProjectionD9Device64_left
  rw [show 24 + 106 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device64_left_0]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device64_left_1]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device64_left_2]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device64_left_3]
  exact w16ProjectionD9Device64_left_4
theorem w16ProjectionD9Device64_ok : proved 2601 2750 w16ProjectionD9Device64 := by
  change skewCheck 2601 2750 319 0 ⟨60,82,24,24,9,16,216⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device64_count w16ProjectionD9Device64_rank w16ProjectionD9Device64_left w16ProjectionD9Device64_right (by decide +kernel)

def w16ProjectionD9Device65 : Device := ⟨⟨115,156,49,49,21,40,159⟩, 229, 0⟩
private theorem w16ProjectionD9Device65_count : triStatsFast 156 49 49 21 = (84535, 7594114, 2653728) := by decide +kernel
private theorem w16ProjectionD9Device65_rank_0 : triRankChunk 115 49 49 21 70 87 0 = 427966 := by decide +kernel
private theorem w16ProjectionD9Device65_rank_1 : triRankChunk 115 49 49 21 70 17 427966 = 2749374 := by decide +kernel
private theorem w16ProjectionD9Device65_rank_2 : triRankChunk 115 49 49 21 17 0 2749374 = 2849181 := by decide +kernel
private theorem w16ProjectionD9Device65_rank : triRankFastB 115 156 49 49 21 = 2849181 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 70 + 87 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device65_rank_0]
  rw [show 87 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device65_rank_1]
  exact w16ProjectionD9Device65_rank_2
private def cML_w16ProjectionD9Device65_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 428, 448, 467, 485, 502, 518, 533, 547, 560, 572, 583, 593, 602, 610, 617, 623, 628, 632, 635, 637]
private def rIL_w16ProjectionD9Device65_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631]
private theorem cMF_w16ProjectionD9Device65_right : cFastB 49 49 21 205 49 49 = 638 := by decide +kernel
private theorem root_w16ProjectionD9Device65_right : Nat.sqrt 638 = 25 := by decide +kernel
private theorem cm_w16ProjectionD9Device65_right : buildCMid 49 49 21 205 (nmin (156 + 1) 49) 0 = cML_w16ProjectionD9Device65_right := by decide +kernel
private theorem rl_w16ProjectionD9Device65_right : buildRInf 40 638 200 1 = rIL_w16ProjectionD9Device65_right := by decide +kernel
private theorem w16ProjectionD9Device65_right_0 : pluckerChunk 156 49 49 21 205 40 25 cML_w16ProjectionD9Device65_right rIL_w16ProjectionD9Device65_right 638 26 228 0 0 = (181321, 7767885) := by decide +kernel
private theorem w16ProjectionD9Device65_right_1 : pluckerChunk 156 49 49 21 205 40 25 cML_w16ProjectionD9Device65_right rIL_w16ProjectionD9Device65_right 638 26 202 181321 7767885 = (1172344, 53060957) := by decide +kernel
private theorem w16ProjectionD9Device65_right_2 : pluckerChunk 156 49 49 21 205 40 25 cML_w16ProjectionD9Device65_right rIL_w16ProjectionD9Device65_right 638 26 176 1172344 53060957 = (2340785, 125161097) := by decide +kernel
private theorem w16ProjectionD9Device65_right_3 : pluckerChunk 156 49 49 21 205 40 25 cML_w16ProjectionD9Device65_right rIL_w16ProjectionD9Device65_right 638 26 150 2340785 125161097 = (3077911, 189660740) := by decide +kernel
private theorem w16ProjectionD9Device65_right_4 : pluckerChunk 156 49 49 21 205 40 25 cML_w16ProjectionD9Device65_right rIL_w16ProjectionD9Device65_right 638 26 124 3077911 189660740 = (3386150, 224408611) := by decide +kernel
private theorem w16ProjectionD9Device65_right_5 : pluckerChunk 156 49 49 21 205 40 25 cML_w16ProjectionD9Device65_right rIL_w16ProjectionD9Device65_right 638 26 98 3386150 224408611 = (3408214, 227409352) := by decide +kernel
private theorem w16ProjectionD9Device65_right_6 : pluckerChunk 156 49 49 21 205 40 25 cML_w16ProjectionD9Device65_right rIL_w16ProjectionD9Device65_right 638 26 72 3408214 227409352 = (3408214, 227409352) := by decide +kernel
private theorem w16ProjectionD9Device65_right_7 : pluckerChunk 156 49 49 21 205 40 25 cML_w16ProjectionD9Device65_right rIL_w16ProjectionD9Device65_right 638 26 46 3408214 227409352 = (3408214, 227409352) := by decide +kernel
private theorem w16ProjectionD9Device65_right_8 : pluckerChunk 156 49 49 21 205 40 25 cML_w16ProjectionD9Device65_right rIL_w16ProjectionD9Device65_right 638 26 20 3408214 227409352 = (3408214, 227409352) := by decide +kernel
private theorem w16ProjectionD9Device65_right_9 : pluckerChunk 156 49 49 21 205 40 25 cML_w16ProjectionD9Device65_right rIL_w16ProjectionD9Device65_right 638 20 0 3408214 227409352 = (3408214, 227409352) := by decide +kernel
private theorem w16ProjectionD9Device65_right : pluckerUGFast 156 49 49 21 205 40 = (3408214, 227409352) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device65_right root_w16ProjectionD9Device65_right cm_w16ProjectionD9Device65_right rl_w16ProjectionD9Device65_right
  rw [show 49 + 205 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device65_right_0]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device65_right_1]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device65_right_2]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device65_right_3]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device65_right_4]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device65_right_5]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device65_right_6]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device65_right_7]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device65_right_8]
  exact w16ProjectionD9Device65_right_9
private def cML_w16ProjectionD9Device65_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 428, 448, 467, 485, 502, 518, 533, 547, 560, 572, 583, 593, 602, 610, 617, 623, 628, 632, 635, 637]
private def rIL_w16ProjectionD9Device65_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600, 625]
private theorem cMF_w16ProjectionD9Device65_left : cFastB 49 49 21 205 49 49 = 638 := by decide +kernel
private theorem root_w16ProjectionD9Device65_left : Nat.sqrt 638 = 25 := by decide +kernel
private theorem cm_w16ProjectionD9Device65_left : buildCMid 49 49 21 205 (nmin (156 + 1) 49) 0 = cML_w16ProjectionD9Device65_left := by decide +kernel
private theorem rl_w16ProjectionD9Device65_left : buildRInf 0 638 200 1 = rIL_w16ProjectionD9Device65_left := by decide +kernel
private theorem w16ProjectionD9Device65_left_0 : pluckerChunk 156 49 49 21 205 0 25 cML_w16ProjectionD9Device65_left rIL_w16ProjectionD9Device65_left 638 26 228 0 0 = (250481, 709645) := by decide +kernel
private theorem w16ProjectionD9Device65_left_1 : pluckerChunk 156 49 49 21 205 0 25 cML_w16ProjectionD9Device65_left rIL_w16ProjectionD9Device65_left 638 26 202 250481 709645 = (1678714, 8565834) := by decide +kernel
private theorem w16ProjectionD9Device65_left_2 : pluckerChunk 156 49 49 21 205 0 25 cML_w16ProjectionD9Device65_left rIL_w16ProjectionD9Device65_left 638 26 176 1678714 8565834 = (3641707, 36263305) := by decide +kernel
private theorem w16ProjectionD9Device65_left_3 : pluckerChunk 156 49 49 21 205 0 25 cML_w16ProjectionD9Device65_left rIL_w16ProjectionD9Device65_left 638 26 150 3641707 36263305 = (5258189, 91840527) := by decide +kernel
private theorem w16ProjectionD9Device65_left_4 : pluckerChunk 156 49 49 21 205 0 25 cML_w16ProjectionD9Device65_left rIL_w16ProjectionD9Device65_left 638 26 124 5258189 91840527 = (6447377, 162959380) := by decide +kernel
private theorem w16ProjectionD9Device65_left_5 : pluckerChunk 156 49 49 21 205 0 25 cML_w16ProjectionD9Device65_left rIL_w16ProjectionD9Device65_left 638 26 98 6447377 162959380 = (7205277, 227556861) := by decide +kernel
private theorem w16ProjectionD9Device65_left_6 : pluckerChunk 156 49 49 21 205 0 25 cML_w16ProjectionD9Device65_left rIL_w16ProjectionD9Device65_left 638 26 72 7205277 227556861 = (7542900, 264570188) := by decide +kernel
private theorem w16ProjectionD9Device65_left_7 : pluckerChunk 156 49 49 21 205 0 25 cML_w16ProjectionD9Device65_left rIL_w16ProjectionD9Device65_left 638 26 46 7542900 264570188 = (7591302, 270941109) := by decide +kernel
private theorem w16ProjectionD9Device65_left_8 : pluckerChunk 156 49 49 21 205 0 25 cML_w16ProjectionD9Device65_left rIL_w16ProjectionD9Device65_left 638 26 20 7591302 270941109 = (7591302, 270941109) := by decide +kernel
private theorem w16ProjectionD9Device65_left_9 : pluckerChunk 156 49 49 21 205 0 25 cML_w16ProjectionD9Device65_left rIL_w16ProjectionD9Device65_left 638 20 0 7591302 270941109 = (7591302, 270941109) := by decide +kernel
private theorem w16ProjectionD9Device65_left : pluckerUGFast 156 49 49 21 205 0 = (7591302, 270941109) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device65_left root_w16ProjectionD9Device65_left cm_w16ProjectionD9Device65_left rl_w16ProjectionD9Device65_left
  rw [show 49 + 205 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device65_left_0]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device65_left_1]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device65_left_2]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device65_left_3]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device65_left_4]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device65_left_5]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device65_left_6]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device65_left_7]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device65_left_8]
  exact w16ProjectionD9Device65_left_9
theorem w16ProjectionD9Device65_ok : proved 2601 2750 w16ProjectionD9Device65 := by
  change skewCheck 2601 2750 229 0 ⟨115,156,49,49,21,40,159⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device65_count w16ProjectionD9Device65_rank w16ProjectionD9Device65_left w16ProjectionD9Device65_right (by decide +kernel)

def w16ProjectionD9Device66 : Device := ⟨⟨75,102,32,32,13,16,84⟩, 319, 0⟩
private theorem w16ProjectionD9Device66_count : triStatsFast 102 32 32 13 = (24360, 1430310, 494655) := by decide +kernel
private theorem w16ProjectionD9Device66_rank_0 : triRankChunk 75 32 32 13 70 33 0 = 286454 := by decide +kernel
private theorem w16ProjectionD9Device66_rank_1 : triRankChunk 75 32 32 13 33 0 286454 = 536144 := by decide +kernel
private theorem w16ProjectionD9Device66_rank : triRankFastB 75 102 32 32 13 = 536144 := by
  apply triRankFastB_of_chunk
  rw [show 102 + 1 = 70 + 33 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device66_rank_0]
  exact w16ProjectionD9Device66_rank_1
private def cML_w16ProjectionD9Device66_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w16ProjectionD9Device66_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268]
private theorem cMF_w16ProjectionD9Device66_right : cFastB 32 32 13 134 32 32 = 280 := by decide +kernel
private theorem root_w16ProjectionD9Device66_right : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w16ProjectionD9Device66_right : buildCMid 32 32 13 134 (nmin (102 + 1) 32) 0 = cML_w16ProjectionD9Device66_right := by decide +kernel
private theorem rl_w16ProjectionD9Device66_right : buildRInf 16 280 200 1 = rIL_w16ProjectionD9Device66_right := by decide +kernel
private theorem w16ProjectionD9Device66_right_0 : pluckerChunk 102 32 32 13 134 16 16 cML_w16ProjectionD9Device66_right rIL_w16ProjectionD9Device66_right 280 26 140 0 0 = (129451, 2440311) := by decide +kernel
private theorem w16ProjectionD9Device66_right_1 : pluckerChunk 102 32 32 13 134 16 16 cML_w16ProjectionD9Device66_right rIL_w16ProjectionD9Device66_right 280 26 114 129451 2440311 = (543232, 13841179) := by decide +kernel
private theorem w16ProjectionD9Device66_right_2 : pluckerChunk 102 32 32 13 134 16 16 cML_w16ProjectionD9Device66_right rIL_w16ProjectionD9Device66_right 280 26 88 543232 13841179 = (789946, 26637417) := by decide +kernel
private theorem w16ProjectionD9Device66_right_3 : pluckerChunk 102 32 32 13 134 16 16 cML_w16ProjectionD9Device66_right rIL_w16ProjectionD9Device66_right 280 26 62 789946 26637417 = (853941, 31431913) := by decide +kernel
private theorem w16ProjectionD9Device66_right_4 : pluckerChunk 102 32 32 13 134 16 16 cML_w16ProjectionD9Device66_right rIL_w16ProjectionD9Device66_right 280 26 36 853941 31431913 = (853953, 31433116) := by decide +kernel
private theorem w16ProjectionD9Device66_right_5 : pluckerChunk 102 32 32 13 134 16 16 cML_w16ProjectionD9Device66_right rIL_w16ProjectionD9Device66_right 280 26 10 853953 31433116 = (853953, 31433116) := by decide +kernel
private theorem w16ProjectionD9Device66_right_6 : pluckerChunk 102 32 32 13 134 16 16 cML_w16ProjectionD9Device66_right rIL_w16ProjectionD9Device66_right 280 10 0 853953 31433116 = (853953, 31433116) := by decide +kernel
private theorem w16ProjectionD9Device66_right : pluckerUGFast 102 32 32 13 134 16 = (853953, 31433116) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device66_right root_w16ProjectionD9Device66_right cm_w16ProjectionD9Device66_right rl_w16ProjectionD9Device66_right
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device66_right_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device66_right_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device66_right_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device66_right_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device66_right_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device66_right_5]
  exact w16ProjectionD9Device66_right_6
private def cML_w16ProjectionD9Device66_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w16ProjectionD9Device66_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272]
private theorem cMF_w16ProjectionD9Device66_left : cFastB 32 32 13 134 32 32 = 280 := by decide +kernel
private theorem root_w16ProjectionD9Device66_left : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w16ProjectionD9Device66_left : buildCMid 32 32 13 134 (nmin (102 + 1) 32) 0 = cML_w16ProjectionD9Device66_left := by decide +kernel
private theorem rl_w16ProjectionD9Device66_left : buildRInf 0 280 200 1 = rIL_w16ProjectionD9Device66_left := by decide +kernel
private theorem w16ProjectionD9Device66_left_0 : pluckerChunk 102 32 32 13 134 0 16 cML_w16ProjectionD9Device66_left rIL_w16ProjectionD9Device66_left 280 26 140 0 0 = (157115, 446935) := by decide +kernel
private theorem w16ProjectionD9Device66_left_1 : pluckerChunk 102 32 32 13 134 0 16 cML_w16ProjectionD9Device66_left rIL_w16ProjectionD9Device66_left 280 26 114 157115 446935 = (708842, 4997393) := by decide +kernel
private theorem w16ProjectionD9Device66_left_2 : pluckerChunk 102 32 32 13 134 0 16 cML_w16ProjectionD9Device66_left rIL_w16ProjectionD9Device66_left 280 26 88 708842 4997393 = (1132899, 16749224) := by decide +kernel
private theorem w16ProjectionD9Device66_left_3 : pluckerChunk 102 32 32 13 134 0 16 cML_w16ProjectionD9Device66_left rIL_w16ProjectionD9Device66_left 280 26 62 1132899 16749224 = (1368252, 29160080) := by decide +kernel
private theorem w16ProjectionD9Device66_left_4 : pluckerChunk 102 32 32 13 134 0 16 cML_w16ProjectionD9Device66_left rIL_w16ProjectionD9Device66_left 280 26 36 1368252 29160080 = (1428988, 33732699) := by decide +kernel
private theorem w16ProjectionD9Device66_left_5 : pluckerChunk 102 32 32 13 134 0 16 cML_w16ProjectionD9Device66_left rIL_w16ProjectionD9Device66_left 280 26 10 1428988 33732699 = (1429227, 33755821) := by decide +kernel
private theorem w16ProjectionD9Device66_left_6 : pluckerChunk 102 32 32 13 134 0 16 cML_w16ProjectionD9Device66_left rIL_w16ProjectionD9Device66_left 280 10 0 1429227 33755821 = (1429227, 33755821) := by decide +kernel
private theorem w16ProjectionD9Device66_left : pluckerUGFast 102 32 32 13 134 0 = (1429227, 33755821) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device66_left root_w16ProjectionD9Device66_left cm_w16ProjectionD9Device66_left rl_w16ProjectionD9Device66_left
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device66_left_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device66_left_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device66_left_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device66_left_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device66_left_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device66_left_5]
  exact w16ProjectionD9Device66_left_6
theorem w16ProjectionD9Device66_ok : proved 2601 2750 w16ProjectionD9Device66 := by
  change skewCheck 2601 2750 319 0 ⟨75,102,32,32,13,16,84⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device66_count w16ProjectionD9Device66_rank w16ProjectionD9Device66_left w16ProjectionD9Device66_right (by decide +kernel)

def w16ProjectionD9Device67 : Device := ⟨⟨70,95,30,30,13,10,64⟩, 319, 0⟩
private theorem w16ProjectionD9Device67_count : triStatsFast 95 30 30 13 = (20412, 1117221, 391125) := by decide +kernel
private theorem w16ProjectionD9Device67_rank_0 : triRankChunk 70 30 30 13 70 26 0 = 275355 := by decide +kernel
private theorem w16ProjectionD9Device67_rank_1 : triRankChunk 70 30 30 13 26 0 275355 = 420259 := by decide +kernel
private theorem w16ProjectionD9Device67_rank : triRankFastB 70 95 30 30 13 = 420259 := by
  apply triRankFastB_of_chunk
  rw [show 95 + 1 = 70 + 26 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device67_rank_0]
  exact w16ProjectionD9Device67_rank_1
private def cML_w16ProjectionD9Device67_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w16ProjectionD9Device67_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235]
private theorem cMF_w16ProjectionD9Device67_right : cFastB 30 30 13 125 30 30 = 252 := by decide +kernel
private theorem root_w16ProjectionD9Device67_right : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w16ProjectionD9Device67_right : buildCMid 30 30 13 125 (nmin (95 + 1) 30) 0 = cML_w16ProjectionD9Device67_right := by decide +kernel
private theorem rl_w16ProjectionD9Device67_right : buildRInf 10 252 200 1 = rIL_w16ProjectionD9Device67_right := by decide +kernel
private theorem w16ProjectionD9Device67_right_0 : pluckerChunk 95 30 30 13 125 10 15 cML_w16ProjectionD9Device67_right rIL_w16ProjectionD9Device67_right 252 26 129 0 0 = (127722, 1641450) := by decide +kernel
private theorem w16ProjectionD9Device67_right_1 : pluckerChunk 95 30 30 13 125 10 15 cML_w16ProjectionD9Device67_right rIL_w16ProjectionD9Device67_right 252 26 103 127722 1641450 = (500718, 9970807) := by decide +kernel
private theorem w16ProjectionD9Device67_right_2 : pluckerChunk 95 30 30 13 125 10 15 cML_w16ProjectionD9Device67_right rIL_w16ProjectionD9Device67_right 252 26 77 500718 9970807 = (714412, 20009329) := by decide +kernel
private theorem w16ProjectionD9Device67_right_3 : pluckerChunk 95 30 30 13 125 10 15 cML_w16ProjectionD9Device67_right rIL_w16ProjectionD9Device67_right 252 26 51 714412 20009329 = (765689, 23577465) := by decide +kernel
private theorem w16ProjectionD9Device67_right_4 : pluckerChunk 95 30 30 13 125 10 15 cML_w16ProjectionD9Device67_right rIL_w16ProjectionD9Device67_right 252 26 25 765689 23577465 = (765689, 23577465) := by decide +kernel
private theorem w16ProjectionD9Device67_right_5 : pluckerChunk 95 30 30 13 125 10 15 cML_w16ProjectionD9Device67_right rIL_w16ProjectionD9Device67_right 252 25 0 765689 23577465 = (765689, 23577465) := by decide +kernel
private theorem w16ProjectionD9Device67_right : pluckerUGFast 95 30 30 13 125 10 = (765689, 23577465) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device67_right root_w16ProjectionD9Device67_right cm_w16ProjectionD9Device67_right rl_w16ProjectionD9Device67_right
  rw [show 30 + 125 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device67_right_0]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device67_right_1]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device67_right_2]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device67_right_3]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device67_right_4]
  exact w16ProjectionD9Device67_right_5
private def cML_w16ProjectionD9Device67_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w16ProjectionD9Device67_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240]
private theorem cMF_w16ProjectionD9Device67_left : cFastB 30 30 13 125 30 30 = 252 := by decide +kernel
private theorem root_w16ProjectionD9Device67_left : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w16ProjectionD9Device67_left : buildCMid 30 30 13 125 (nmin (95 + 1) 30) 0 = cML_w16ProjectionD9Device67_left := by decide +kernel
private theorem rl_w16ProjectionD9Device67_left : buildRInf 0 252 200 1 = rIL_w16ProjectionD9Device67_left := by decide +kernel
private theorem w16ProjectionD9Device67_left_0 : pluckerChunk 95 30 30 13 125 0 15 cML_w16ProjectionD9Device67_left rIL_w16ProjectionD9Device67_left 252 26 129 0 0 = (145012, 412880) := by decide +kernel
private theorem w16ProjectionD9Device67_left_1 : pluckerChunk 95 30 30 13 125 0 15 cML_w16ProjectionD9Device67_left rIL_w16ProjectionD9Device67_left 252 26 103 145012 412880 = (607102, 4521672) := by decide +kernel
private theorem w16ProjectionD9Device67_left_2 : pluckerChunk 95 30 30 13 125 0 15 cML_w16ProjectionD9Device67_left rIL_w16ProjectionD9Device67_left 252 26 77 607102 4521672 = (935768, 14249718) := by decide +kernel
private theorem w16ProjectionD9Device67_left_3 : pluckerChunk 95 30 30 13 125 0 15 cML_w16ProjectionD9Device67_left rIL_w16ProjectionD9Device67_left 252 26 51 935768 14249718 = (1094412, 22855007) := by decide +kernel
private theorem w16ProjectionD9Device67_left_4 : pluckerChunk 95 30 30 13 125 0 15 cML_w16ProjectionD9Device67_left rIL_w16ProjectionD9Device67_left 252 26 25 1094412 22855007 = (1116984, 24549470) := by decide +kernel
private theorem w16ProjectionD9Device67_left_5 : pluckerChunk 95 30 30 13 125 0 15 cML_w16ProjectionD9Device67_left rIL_w16ProjectionD9Device67_left 252 25 0 1116984 24549470 = (1116984, 24549470) := by decide +kernel
private theorem w16ProjectionD9Device67_left : pluckerUGFast 95 30 30 13 125 0 = (1116984, 24549470) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device67_left root_w16ProjectionD9Device67_left cm_w16ProjectionD9Device67_left rl_w16ProjectionD9Device67_left
  rw [show 30 + 125 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device67_left_0]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device67_left_1]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device67_left_2]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device67_left_3]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device67_left_4]
  exact w16ProjectionD9Device67_left_5
theorem w16ProjectionD9Device67_ok : proved 2601 2750 w16ProjectionD9Device67 := by
  change skewCheck 2601 2750 319 0 ⟨70,95,30,30,13,10,64⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device67_count w16ProjectionD9Device67_rank w16ProjectionD9Device67_left w16ProjectionD9Device67_right (by decide +kernel)

def w16ProjectionD9Device68 : Device := ⟨⟨61,83,26,26,11,10,76⟩, 319, 0⟩
private theorem w16ProjectionD9Device68_count : triStatsFast 83 26 26 11 = (13632, 651152, 225518) := by decide +kernel
private theorem w16ProjectionD9Device68_rank_0 : triRankChunk 61 26 26 11 70 14 0 = 216055 := by decide +kernel
private theorem w16ProjectionD9Device68_rank_1 : triRankChunk 61 26 26 11 14 0 216055 = 244562 := by decide +kernel
private theorem w16ProjectionD9Device68_rank : triRankFastB 61 83 26 26 11 = 244562 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device68_rank_0]
  exact w16ProjectionD9Device68_rank_1
private def cML_w16ProjectionD9Device68_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w16ProjectionD9Device68_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177]
private theorem cMF_w16ProjectionD9Device68_right : cFastB 26 26 11 109 26 26 = 192 := by decide +kernel
private theorem root_w16ProjectionD9Device68_right : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w16ProjectionD9Device68_right : buildCMid 26 26 11 109 (nmin (83 + 1) 26) 0 = cML_w16ProjectionD9Device68_right := by decide +kernel
private theorem rl_w16ProjectionD9Device68_right : buildRInf 10 192 200 1 = rIL_w16ProjectionD9Device68_right := by decide +kernel
private theorem w16ProjectionD9Device68_right_0 : pluckerChunk 83 26 26 11 109 10 13 cML_w16ProjectionD9Device68_right rIL_w16ProjectionD9Device68_right 192 26 109 0 0 = (106779, 1374220) := by decide +kernel
private theorem w16ProjectionD9Device68_right_1 : pluckerChunk 83 26 26 11 109 10 13 cML_w16ProjectionD9Device68_right rIL_w16ProjectionD9Device68_right 192 26 83 106779 1374220 = (330520, 6994879) := by decide +kernel
private theorem w16ProjectionD9Device68_right_2 : pluckerChunk 83 26 26 11 109 10 13 cML_w16ProjectionD9Device68_right rIL_w16ProjectionD9Device68_right 192 26 57 330520 6994879 = (424549, 11662784) := by decide +kernel
private theorem w16ProjectionD9Device68_right_3 : pluckerChunk 83 26 26 11 109 10 13 cML_w16ProjectionD9Device68_right rIL_w16ProjectionD9Device68_right 192 26 31 424549 11662784 = (429264, 11993508) := by decide +kernel
private theorem w16ProjectionD9Device68_right_4 : pluckerChunk 83 26 26 11 109 10 13 cML_w16ProjectionD9Device68_right rIL_w16ProjectionD9Device68_right 192 26 5 429264 11993508 = (429264, 11993508) := by decide +kernel
private theorem w16ProjectionD9Device68_right_5 : pluckerChunk 83 26 26 11 109 10 13 cML_w16ProjectionD9Device68_right rIL_w16ProjectionD9Device68_right 192 5 0 429264 11993508 = (429264, 11993508) := by decide +kernel
private theorem w16ProjectionD9Device68_right : pluckerUGFast 83 26 26 11 109 10 = (429264, 11993508) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device68_right root_w16ProjectionD9Device68_right cm_w16ProjectionD9Device68_right rl_w16ProjectionD9Device68_right
  rw [show 26 + 109 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device68_right_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device68_right_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device68_right_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device68_right_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device68_right_4]
  exact w16ProjectionD9Device68_right_5
private def cML_w16ProjectionD9Device68_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_w16ProjectionD9Device68_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182]
private theorem cMF_w16ProjectionD9Device68_left : cFastB 26 26 11 109 26 26 = 192 := by decide +kernel
private theorem root_w16ProjectionD9Device68_left : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_w16ProjectionD9Device68_left : buildCMid 26 26 11 109 (nmin (83 + 1) 26) 0 = cML_w16ProjectionD9Device68_left := by decide +kernel
private theorem rl_w16ProjectionD9Device68_left : buildRInf 0 192 200 1 = rIL_w16ProjectionD9Device68_left := by decide +kernel
private theorem w16ProjectionD9Device68_left_0 : pluckerChunk 83 26 26 11 109 0 13 cML_w16ProjectionD9Device68_left rIL_w16ProjectionD9Device68_left 192 26 109 0 0 = (124049, 354482) := by decide +kernel
private theorem w16ProjectionD9Device68_left_1 : pluckerChunk 83 26 26 11 109 0 13 cML_w16ProjectionD9Device68_left rIL_w16ProjectionD9Device68_left 192 26 83 124049 354482 = (421111, 3618646) := by decide +kernel
private theorem w16ProjectionD9Device68_left_2 : pluckerChunk 83 26 26 11 109 0 13 cML_w16ProjectionD9Device68_left rIL_w16ProjectionD9Device68_left 192 26 57 421111 3618646 = (598301, 9605432) := by decide +kernel
private theorem w16ProjectionD9Device68_left_3 : pluckerChunk 83 26 26 11 109 0 13 cML_w16ProjectionD9Device68_left rIL_w16ProjectionD9Device68_left 192 26 31 598301 9605432 = (650539, 12562847) := by decide +kernel
private theorem w16ProjectionD9Device68_left_4 : pluckerChunk 83 26 26 11 109 0 13 cML_w16ProjectionD9Device68_left rIL_w16ProjectionD9Device68_left 192 26 5 650539 12562847 = (650945, 12594044) := by decide +kernel
private theorem w16ProjectionD9Device68_left_5 : pluckerChunk 83 26 26 11 109 0 13 cML_w16ProjectionD9Device68_left rIL_w16ProjectionD9Device68_left 192 5 0 650945 12594044 = (650945, 12594044) := by decide +kernel
private theorem w16ProjectionD9Device68_left : pluckerUGFast 83 26 26 11 109 0 = (650945, 12594044) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device68_left root_w16ProjectionD9Device68_left cm_w16ProjectionD9Device68_left rl_w16ProjectionD9Device68_left
  rw [show 26 + 109 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device68_left_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device68_left_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device68_left_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device68_left_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device68_left_4]
  exact w16ProjectionD9Device68_left_5
theorem w16ProjectionD9Device68_ok : proved 2601 2750 w16ProjectionD9Device68 := by
  change skewCheck 2601 2750 319 0 ⟨61,83,26,26,11,10,76⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device68_count w16ProjectionD9Device68_rank w16ProjectionD9Device68_left w16ProjectionD9Device68_right (by decide +kernel)

def w16ProjectionD9Device69 : Device := ⟨⟨57,78,24,24,10,6,61⟩, 319, 0⟩
private theorem w16ProjectionD9Device69_count : triStatsFast 78 24 24 10 = (11055, 495110, 168465) := by decide +kernel
private theorem w16ProjectionD9Device69_rank_0 : triRankChunk 57 24 24 10 70 9 0 = 176271 := by decide +kernel
private theorem w16ProjectionD9Device69_rank_1 : triRankChunk 57 24 24 10 9 0 176271 = 184686 := by decide +kernel
private theorem w16ProjectionD9Device69_rank : triRankFastB 57 78 24 24 10 = 184686 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device69_rank_0]
  exact w16ProjectionD9Device69_rank_1
private def cML_w16ProjectionD9Device69_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w16ProjectionD9Device69_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162]
private theorem cMF_w16ProjectionD9Device69_right : cFastB 24 24 10 102 24 24 = 165 := by decide +kernel
private theorem root_w16ProjectionD9Device69_right : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w16ProjectionD9Device69_right : buildCMid 24 24 10 102 (nmin (78 + 1) 24) 0 = cML_w16ProjectionD9Device69_right := by decide +kernel
private theorem rl_w16ProjectionD9Device69_right : buildRInf 6 165 200 1 = rIL_w16ProjectionD9Device69_right := by decide +kernel
private theorem w16ProjectionD9Device69_right_0 : pluckerChunk 78 24 24 10 102 6 12 cML_w16ProjectionD9Device69_right rIL_w16ProjectionD9Device69_right 165 26 100 0 0 = (103767, 929021) := by decide +kernel
private theorem w16ProjectionD9Device69_right_1 : pluckerChunk 78 24 24 10 102 6 12 cML_w16ProjectionD9Device69_right rIL_w16ProjectionD9Device69_right 165 26 74 103767 929021 = (291061, 5087586) := by decide +kernel
private theorem w16ProjectionD9Device69_right_2 : pluckerChunk 78 24 24 10 102 6 12 cML_w16ProjectionD9Device69_right rIL_w16ProjectionD9Device69_right 165 26 48 291061 5087586 = (367101, 8618078) := by decide +kernel
private theorem w16ProjectionD9Device69_right_3 : pluckerChunk 78 24 24 10 102 6 12 cML_w16ProjectionD9Device69_right rIL_w16ProjectionD9Device69_right 165 26 22 367101 8618078 = (370304, 8831215) := by decide +kernel
private theorem w16ProjectionD9Device69_right_4 : pluckerChunk 78 24 24 10 102 6 12 cML_w16ProjectionD9Device69_right rIL_w16ProjectionD9Device69_right 165 22 0 370304 8831215 = (370304, 8831215) := by decide +kernel
private theorem w16ProjectionD9Device69_right : pluckerUGFast 78 24 24 10 102 6 = (370304, 8831215) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device69_right root_w16ProjectionD9Device69_right cm_w16ProjectionD9Device69_right rl_w16ProjectionD9Device69_right
  rw [show 24 + 102 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device69_right_0]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device69_right_1]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device69_right_2]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device69_right_3]
  exact w16ProjectionD9Device69_right_4
private def cML_w16ProjectionD9Device69_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_w16ProjectionD9Device69_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156]
private theorem cMF_w16ProjectionD9Device69_left : cFastB 24 24 10 102 24 24 = 165 := by decide +kernel
private theorem root_w16ProjectionD9Device69_left : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_w16ProjectionD9Device69_left : buildCMid 24 24 10 102 (nmin (78 + 1) 24) 0 = cML_w16ProjectionD9Device69_left := by decide +kernel
private theorem rl_w16ProjectionD9Device69_left : buildRInf 0 165 200 1 = rIL_w16ProjectionD9Device69_left := by decide +kernel
private theorem w16ProjectionD9Device69_left_0 : pluckerChunk 78 24 24 10 102 0 12 cML_w16ProjectionD9Device69_left rIL_w16ProjectionD9Device69_left 165 26 100 0 0 = (114100, 330031) := by decide +kernel
private theorem w16ProjectionD9Device69_left_1 : pluckerChunk 78 24 24 10 102 0 12 cML_w16ProjectionD9Device69_left rIL_w16ProjectionD9Device69_left 165 26 74 114100 330031 = (345354, 3194510) := by decide +kernel
private theorem w16ProjectionD9Device69_left_2 : pluckerChunk 78 24 24 10 102 0 12 cML_w16ProjectionD9Device69_left rIL_w16ProjectionD9Device69_left 165 26 48 345354 3194510 = (470401, 7668876) := by decide +kernel
private theorem w16ProjectionD9Device69_left_3 : pluckerChunk 78 24 24 10 102 0 12 cML_w16ProjectionD9Device69_left rIL_w16ProjectionD9Device69_left 165 26 22 470401 7668876 = (494915, 9068902) := by decide +kernel
private theorem w16ProjectionD9Device69_left_4 : pluckerChunk 78 24 24 10 102 0 12 cML_w16ProjectionD9Device69_left rIL_w16ProjectionD9Device69_left 165 22 0 494915 9068902 = (494915, 9068902) := by decide +kernel
private theorem w16ProjectionD9Device69_left : pluckerUGFast 78 24 24 10 102 0 = (494915, 9068902) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device69_left root_w16ProjectionD9Device69_left cm_w16ProjectionD9Device69_left rl_w16ProjectionD9Device69_left
  rw [show 24 + 102 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device69_left_0]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device69_left_1]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device69_left_2]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device69_left_3]
  exact w16ProjectionD9Device69_left_4
theorem w16ProjectionD9Device69_ok : proved 2601 2750 w16ProjectionD9Device69 := by
  change skewCheck 2601 2750 319 0 ⟨57,78,24,24,10,6,61⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device69_count w16ProjectionD9Device69_rank w16ProjectionD9Device69_left w16ProjectionD9Device69_right (by decide +kernel)

def w16ProjectionD9Device70 : Device := ⟨⟨52,71,21,21,8,5,70⟩, 319, 0⟩
private theorem w16ProjectionD9Device70_count : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem w16ProjectionD9Device70_rank_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem w16ProjectionD9Device70_rank_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
private theorem w16ProjectionD9Device70_rank : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD9Device70_rank_0]
  exact w16ProjectionD9Device70_rank_1
private def cML_w16ProjectionD9Device70_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w16ProjectionD9Device70_right : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124]
private theorem cMF_w16ProjectionD9Device70_right : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w16ProjectionD9Device70_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device70_right : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w16ProjectionD9Device70_right := by decide +kernel
private theorem rl_w16ProjectionD9Device70_right : buildRInf 5 126 200 1 = rIL_w16ProjectionD9Device70_right := by decide +kernel
private theorem w16ProjectionD9Device70_right_0 : pluckerChunk 71 21 21 8 92 5 11 cML_w16ProjectionD9Device70_right rIL_w16ProjectionD9Device70_right 126 26 87 0 0 = (86090, 728195) := by decide +kernel
private theorem w16ProjectionD9Device70_right_1 : pluckerChunk 71 21 21 8 92 5 11 cML_w16ProjectionD9Device70_right rIL_w16ProjectionD9Device70_right 126 26 61 86090 728195 = (205356, 3551589) := by decide +kernel
private theorem w16ProjectionD9Device70_right_2 : pluckerChunk 71 21 21 8 92 5 11 cML_w16ProjectionD9Device70_right rIL_w16ProjectionD9Device70_right 126 26 35 205356 3551589 = (240694, 5198183) := by decide +kernel
private theorem w16ProjectionD9Device70_right_3 : pluckerChunk 71 21 21 8 92 5 11 cML_w16ProjectionD9Device70_right rIL_w16ProjectionD9Device70_right 126 26 9 240694 5198183 = (240757, 5202448) := by decide +kernel
private theorem w16ProjectionD9Device70_right_4 : pluckerChunk 71 21 21 8 92 5 11 cML_w16ProjectionD9Device70_right rIL_w16ProjectionD9Device70_right 126 9 0 240757 5202448 = (240757, 5202448) := by decide +kernel
private theorem w16ProjectionD9Device70_right : pluckerUGFast 71 21 21 8 92 5 = (240757, 5202448) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device70_right root_w16ProjectionD9Device70_right cm_w16ProjectionD9Device70_right rl_w16ProjectionD9Device70_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device70_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device70_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device70_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device70_right_3]
  exact w16ProjectionD9Device70_right_4
private def cML_w16ProjectionD9Device70_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w16ProjectionD9Device70_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_w16ProjectionD9Device70_left : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w16ProjectionD9Device70_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w16ProjectionD9Device70_left : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w16ProjectionD9Device70_left := by decide +kernel
private theorem rl_w16ProjectionD9Device70_left : buildRInf 0 126 200 1 = rIL_w16ProjectionD9Device70_left := by decide +kernel
private theorem w16ProjectionD9Device70_left_0 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device70_left rIL_w16ProjectionD9Device70_left 126 26 87 0 0 = (94516, 294947) := by decide +kernel
private theorem w16ProjectionD9Device70_left_1 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device70_left rIL_w16ProjectionD9Device70_left 126 26 61 94516 294947 = (243598, 2520412) := by decide +kernel
private theorem w16ProjectionD9Device70_left_2 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device70_left rIL_w16ProjectionD9Device70_left 126 26 35 243598 2520412 = (309172, 5050697) := by decide +kernel
private theorem w16ProjectionD9Device70_left_3 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device70_left rIL_w16ProjectionD9Device70_left 126 26 9 309172 5050697 = (313918, 5326452) := by decide +kernel
private theorem w16ProjectionD9Device70_left_4 : pluckerChunk 71 21 21 8 92 0 11 cML_w16ProjectionD9Device70_left rIL_w16ProjectionD9Device70_left 126 9 0 313918 5326452 = (313918, 5326452) := by decide +kernel
private theorem w16ProjectionD9Device70_left : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device70_left root_w16ProjectionD9Device70_left cm_w16ProjectionD9Device70_left rl_w16ProjectionD9Device70_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device70_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device70_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device70_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device70_left_3]
  exact w16ProjectionD9Device70_left_4
theorem w16ProjectionD9Device70_ok : proved 2601 2750 w16ProjectionD9Device70 := by
  change skewCheck 2601 2750 319 0 ⟨52,71,21,21,8,5,70⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device70_count w16ProjectionD9Device70_rank w16ProjectionD9Device70_left w16ProjectionD9Device70_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece9

section BundlePiece10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD9Device71 : Device := ⟨⟨46,63,19,19,7,3,67⟩, 319, 0⟩
private theorem w16ProjectionD9Device71_count : triStatsFast 63 19 19 7 = (5668, 204464, 67104) := by decide +kernel
private theorem w16ProjectionD9Device71_rank_0 : triRankChunk 46 19 19 7 64 0 0 = 76935 := by decide +kernel
private theorem w16ProjectionD9Device71_rank : triRankFastB 46 63 19 19 7 = 76935 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device71_rank_0
private def cML_w16ProjectionD9Device71_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_w16ProjectionD9Device71_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103]
private theorem cMF_w16ProjectionD9Device71_right : cFastB 19 19 7 82 19 19 = 104 := by decide +kernel
private theorem root_w16ProjectionD9Device71_right : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_w16ProjectionD9Device71_right : buildCMid 19 19 7 82 (nmin (63 + 1) 19) 0 = cML_w16ProjectionD9Device71_right := by decide +kernel
private theorem rl_w16ProjectionD9Device71_right : buildRInf 3 104 200 1 = rIL_w16ProjectionD9Device71_right := by decide +kernel
private theorem w16ProjectionD9Device71_right_0 : pluckerChunk 63 19 19 7 82 3 10 cML_w16ProjectionD9Device71_right rIL_w16ProjectionD9Device71_right 104 26 75 0 0 = (70394, 479376) := by decide +kernel
private theorem w16ProjectionD9Device71_right_1 : pluckerChunk 63 19 19 7 82 3 10 cML_w16ProjectionD9Device71_right rIL_w16ProjectionD9Device71_right 104 26 49 70394 479376 = (152275, 2316700) := by decide +kernel
private theorem w16ProjectionD9Device71_right_2 : pluckerChunk 63 19 19 7 82 3 10 cML_w16ProjectionD9Device71_right rIL_w16ProjectionD9Device71_right 104 26 23 152275 2316700 = (168570, 3029588) := by decide +kernel
private theorem w16ProjectionD9Device71_right_3 : pluckerChunk 63 19 19 7 82 3 10 cML_w16ProjectionD9Device71_right rIL_w16ProjectionD9Device71_right 104 23 0 168570 3029588 = (168570, 3029588) := by decide +kernel
private theorem w16ProjectionD9Device71_right : pluckerUGFast 63 19 19 7 82 3 = (168570, 3029588) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device71_right root_w16ProjectionD9Device71_right cm_w16ProjectionD9Device71_right rl_w16ProjectionD9Device71_right
  rw [show 19 + 82 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device71_right_0]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device71_right_1]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device71_right_2]
  exact w16ProjectionD9Device71_right_3
private def cML_w16ProjectionD9Device71_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_w16ProjectionD9Device71_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100]
private theorem cMF_w16ProjectionD9Device71_left : cFastB 19 19 7 82 19 19 = 104 := by decide +kernel
private theorem root_w16ProjectionD9Device71_left : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_w16ProjectionD9Device71_left : buildCMid 19 19 7 82 (nmin (63 + 1) 19) 0 = cML_w16ProjectionD9Device71_left := by decide +kernel
private theorem rl_w16ProjectionD9Device71_left : buildRInf 0 104 200 1 = rIL_w16ProjectionD9Device71_left := by decide +kernel
private theorem w16ProjectionD9Device71_left_0 : pluckerChunk 63 19 19 7 82 0 10 cML_w16ProjectionD9Device71_left rIL_w16ProjectionD9Device71_left 104 26 75 0 0 = (75402, 254623) := by decide +kernel
private theorem w16ProjectionD9Device71_left_1 : pluckerChunk 63 19 19 7 82 0 10 cML_w16ProjectionD9Device71_left rIL_w16ProjectionD9Device71_left 104 26 49 75402 254623 = (173893, 1890281) := by decide +kernel
private theorem w16ProjectionD9Device71_left_2 : pluckerChunk 63 19 19 7 82 0 10 cML_w16ProjectionD9Device71_left rIL_w16ProjectionD9Device71_left 104 26 23 173893 1890281 = (203967, 3066849) := by decide +kernel
private theorem w16ProjectionD9Device71_left_3 : pluckerChunk 63 19 19 7 82 0 10 cML_w16ProjectionD9Device71_left rIL_w16ProjectionD9Device71_left 104 23 0 203967 3066849 = (204103, 3074839) := by decide +kernel
private theorem w16ProjectionD9Device71_left : pluckerUGFast 63 19 19 7 82 0 = (204103, 3074839) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device71_left root_w16ProjectionD9Device71_left cm_w16ProjectionD9Device71_left rl_w16ProjectionD9Device71_left
  rw [show 19 + 82 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device71_left_0]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device71_left_1]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device71_left_2]
  exact w16ProjectionD9Device71_left_3
theorem w16ProjectionD9Device71_ok : proved 2601 2750 w16ProjectionD9Device71 := by
  change skewCheck 2601 2750 319 0 ⟨46,63,19,19,7,3,67⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device71_count w16ProjectionD9Device71_rank w16ProjectionD9Device71_left w16ProjectionD9Device71_right (by decide +kernel)

def w16ProjectionD9Device72 : Device := ⟨⟨43,59,17,17,6,2,73⟩, 319, 0⟩
private theorem w16ProjectionD9Device72_count : triStatsFast 59 17 17 6 = (4326, 145334, 45528) := by decide +kernel
private theorem w16ProjectionD9Device72_rank_0 : triRankChunk 43 17 17 6 60 0 0 = 55258 := by decide +kernel
private theorem w16ProjectionD9Device72_rank : triRankFastB 43 59 17 17 6 = 55258 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device72_rank_0
private def cML_w16ProjectionD9Device72_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_w16ProjectionD9Device72_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem cMF_w16ProjectionD9Device72_right : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_w16ProjectionD9Device72_right : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_w16ProjectionD9Device72_right : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_w16ProjectionD9Device72_right := by decide +kernel
private theorem rl_w16ProjectionD9Device72_right : buildRInf 2 84 200 1 = rIL_w16ProjectionD9Device72_right := by decide +kernel
private theorem w16ProjectionD9Device72_right_0 : pluckerChunk 59 17 17 6 76 2 9 cML_w16ProjectionD9Device72_right rIL_w16ProjectionD9Device72_right 84 26 67 0 0 = (58836, 366903) := by decide +kernel
private theorem w16ProjectionD9Device72_right_1 : pluckerChunk 59 17 17 6 76 2 9 cML_w16ProjectionD9Device72_right rIL_w16ProjectionD9Device72_right 84 26 41 58836 366903 = (117409, 1692228) := by decide +kernel
private theorem w16ProjectionD9Device72_right_2 : pluckerChunk 59 17 17 6 76 2 9 cML_w16ProjectionD9Device72_right rIL_w16ProjectionD9Device72_right 84 26 15 117409 1692228 = (125992, 2061644) := by decide +kernel
private theorem w16ProjectionD9Device72_right_3 : pluckerChunk 59 17 17 6 76 2 9 cML_w16ProjectionD9Device72_right rIL_w16ProjectionD9Device72_right 84 15 0 125992 2061644 = (125992, 2061644) := by decide +kernel
private theorem w16ProjectionD9Device72_right : pluckerUGFast 59 17 17 6 76 2 = (125992, 2061644) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device72_right root_w16ProjectionD9Device72_right cm_w16ProjectionD9Device72_right rl_w16ProjectionD9Device72_right
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device72_right_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device72_right_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device72_right_2]
  exact w16ProjectionD9Device72_right_3
private def cML_w16ProjectionD9Device72_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_w16ProjectionD9Device72_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w16ProjectionD9Device72_left : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_w16ProjectionD9Device72_left : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_w16ProjectionD9Device72_left : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_w16ProjectionD9Device72_left := by decide +kernel
private theorem rl_w16ProjectionD9Device72_left : buildRInf 0 84 200 1 = rIL_w16ProjectionD9Device72_left := by decide +kernel
private theorem w16ProjectionD9Device72_left_0 : pluckerChunk 59 17 17 6 76 0 9 cML_w16ProjectionD9Device72_left rIL_w16ProjectionD9Device72_left 84 26 67 0 0 = (62104, 232448) := by decide +kernel
private theorem w16ProjectionD9Device72_left_1 : pluckerChunk 59 17 17 6 76 0 9 cML_w16ProjectionD9Device72_left rIL_w16ProjectionD9Device72_left 84 26 41 62104 232448 = (130234, 1492977) := by decide +kernel
private theorem w16ProjectionD9Device72_left_2 : pluckerChunk 59 17 17 6 76 0 9 cML_w16ProjectionD9Device72_left rIL_w16ProjectionD9Device72_left 84 26 15 130234 1492977 = (144994, 2080789) := by decide +kernel
private theorem w16ProjectionD9Device72_left_3 : pluckerChunk 59 17 17 6 76 0 9 cML_w16ProjectionD9Device72_left rIL_w16ProjectionD9Device72_left 84 15 0 144994 2080789 = (144994, 2080789) := by decide +kernel
private theorem w16ProjectionD9Device72_left : pluckerUGFast 59 17 17 6 76 0 = (144994, 2080789) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device72_left root_w16ProjectionD9Device72_left cm_w16ProjectionD9Device72_left rl_w16ProjectionD9Device72_left
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device72_left_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device72_left_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device72_left_2]
  exact w16ProjectionD9Device72_left_3
theorem w16ProjectionD9Device72_ok : proved 2601 2750 w16ProjectionD9Device72 := by
  change skewCheck 2601 2750 319 0 ⟨43,59,17,17,6,2,73⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device72_count w16ProjectionD9Device72_rank w16ProjectionD9Device72_left w16ProjectionD9Device72_right (by decide +kernel)

def w16ProjectionD9Device73 : Device := ⟨⟨38,52,15,15,6,1,69⟩, 319, 0⟩
private theorem w16ProjectionD9Device73_count : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel
private theorem w16ProjectionD9Device73_rank_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
private theorem w16ProjectionD9Device73_rank : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device73_rank_0
private def cML_w16ProjectionD9Device73_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w16ProjectionD9Device73_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_w16ProjectionD9Device73_right : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_w16ProjectionD9Device73_right : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w16ProjectionD9Device73_right : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_w16ProjectionD9Device73_right := by decide +kernel
private theorem rl_w16ProjectionD9Device73_right : buildRInf 1 70 200 1 = rIL_w16ProjectionD9Device73_right := by decide +kernel
private theorem w16ProjectionD9Device73_right_0 : pluckerChunk 52 15 15 6 67 1 8 cML_w16ProjectionD9Device73_right rIL_w16ProjectionD9Device73_right 70 26 56 0 0 = (46278, 253471) := by decide +kernel
private theorem w16ProjectionD9Device73_right_1 : pluckerChunk 52 15 15 6 67 1 8 cML_w16ProjectionD9Device73_right rIL_w16ProjectionD9Device73_right 70 26 30 46278 253471 = (84133, 1085146) := by decide +kernel
private theorem w16ProjectionD9Device73_right_2 : pluckerChunk 52 15 15 6 67 1 8 cML_w16ProjectionD9Device73_right rIL_w16ProjectionD9Device73_right 70 26 4 84133 1085146 = (86716, 1191345) := by decide +kernel
private theorem w16ProjectionD9Device73_right_3 : pluckerChunk 52 15 15 6 67 1 8 cML_w16ProjectionD9Device73_right rIL_w16ProjectionD9Device73_right 70 4 0 86716 1191345 = (86716, 1191345) := by decide +kernel
private theorem w16ProjectionD9Device73_right : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device73_right root_w16ProjectionD9Device73_right cm_w16ProjectionD9Device73_right rl_w16ProjectionD9Device73_right
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device73_right_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device73_right_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device73_right_2]
  exact w16ProjectionD9Device73_right_3
private def cML_w16ProjectionD9Device73_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w16ProjectionD9Device73_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_w16ProjectionD9Device73_left : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_w16ProjectionD9Device73_left : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w16ProjectionD9Device73_left : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_w16ProjectionD9Device73_left := by decide +kernel
private theorem rl_w16ProjectionD9Device73_left : buildRInf 0 70 200 1 = rIL_w16ProjectionD9Device73_left := by decide +kernel
private theorem w16ProjectionD9Device73_left_0 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD9Device73_left rIL_w16ProjectionD9Device73_left 70 26 56 0 0 = (47930, 196465) := by decide +kernel
private theorem w16ProjectionD9Device73_left_1 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD9Device73_left rIL_w16ProjectionD9Device73_left 70 26 30 47930 196465 = (90117, 1032963) := by decide +kernel
private theorem w16ProjectionD9Device73_left_2 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD9Device73_left rIL_w16ProjectionD9Device73_left 70 26 4 90117 1032963 = (94281, 1196578) := by decide +kernel
private theorem w16ProjectionD9Device73_left_3 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD9Device73_left rIL_w16ProjectionD9Device73_left 70 4 0 94281 1196578 = (94281, 1196578) := by decide +kernel
private theorem w16ProjectionD9Device73_left : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device73_left root_w16ProjectionD9Device73_left cm_w16ProjectionD9Device73_left rl_w16ProjectionD9Device73_left
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device73_left_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device73_left_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device73_left_2]
  exact w16ProjectionD9Device73_left_3
theorem w16ProjectionD9Device73_ok : proved 2601 2750 w16ProjectionD9Device73 := by
  change skewCheck 2601 2750 319 0 ⟨38,52,15,15,6,1,69⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device73_count w16ProjectionD9Device73_rank w16ProjectionD9Device73_left w16ProjectionD9Device73_right (by decide +kernel)

def w16ProjectionD9Device74 : Device := ⟨⟨38,52,15,15,5,1,92⟩, 319, 0⟩
private theorem w16ProjectionD9Device74_count : triStatsFast 52 15 15 5 = (3003, 88913, 27585) := by decide +kernel
private theorem w16ProjectionD9Device74_rank_0 : triRankChunk 38 15 15 5 53 0 0 = 34116 := by decide +kernel
private theorem w16ProjectionD9Device74_rank : triRankFastB 38 52 15 15 5 = 34116 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device74_rank_0
private def cML_w16ProjectionD9Device74_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_w16ProjectionD9Device74_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem cMF_w16ProjectionD9Device74_right : cFastB 15 15 5 67 15 15 = 66 := by decide +kernel
private theorem root_w16ProjectionD9Device74_right : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_w16ProjectionD9Device74_right : buildCMid 15 15 5 67 (nmin (52 + 1) 15) 0 = cML_w16ProjectionD9Device74_right := by decide +kernel
private theorem rl_w16ProjectionD9Device74_right : buildRInf 1 66 200 1 = rIL_w16ProjectionD9Device74_right := by decide +kernel
private theorem w16ProjectionD9Device74_right_0 : pluckerChunk 52 15 15 5 67 1 8 cML_w16ProjectionD9Device74_right rIL_w16ProjectionD9Device74_right 66 26 56 0 0 = (44121, 247920) := by decide +kernel
private theorem w16ProjectionD9Device74_right_1 : pluckerChunk 52 15 15 5 67 1 8 cML_w16ProjectionD9Device74_right rIL_w16ProjectionD9Device74_right 66 26 30 44121 247920 = (79299, 1031053) := by decide +kernel
private theorem w16ProjectionD9Device74_right_2 : pluckerChunk 52 15 15 5 67 1 8 cML_w16ProjectionD9Device74_right rIL_w16ProjectionD9Device74_right 66 26 4 79299 1031053 = (81557, 1124599) := by decide +kernel
private theorem w16ProjectionD9Device74_right_3 : pluckerChunk 52 15 15 5 67 1 8 cML_w16ProjectionD9Device74_right rIL_w16ProjectionD9Device74_right 66 4 0 81557 1124599 = (81557, 1124599) := by decide +kernel
private theorem w16ProjectionD9Device74_right : pluckerUGFast 52 15 15 5 67 1 = (81557, 1124599) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device74_right root_w16ProjectionD9Device74_right cm_w16ProjectionD9Device74_right rl_w16ProjectionD9Device74_right
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device74_right_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device74_right_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device74_right_2]
  exact w16ProjectionD9Device74_right_3
private def cML_w16ProjectionD9Device74_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_w16ProjectionD9Device74_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_w16ProjectionD9Device74_left : cFastB 15 15 5 67 15 15 = 66 := by decide +kernel
private theorem root_w16ProjectionD9Device74_left : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_w16ProjectionD9Device74_left : buildCMid 15 15 5 67 (nmin (52 + 1) 15) 0 = cML_w16ProjectionD9Device74_left := by decide +kernel
private theorem rl_w16ProjectionD9Device74_left : buildRInf 0 66 200 1 = rIL_w16ProjectionD9Device74_left := by decide +kernel
private theorem w16ProjectionD9Device74_left_0 : pluckerChunk 52 15 15 5 67 0 8 cML_w16ProjectionD9Device74_left rIL_w16ProjectionD9Device74_left 66 26 56 0 0 = (45707, 193583) := by decide +kernel
private theorem w16ProjectionD9Device74_left_1 : pluckerChunk 52 15 15 5 67 0 8 cML_w16ProjectionD9Device74_left rIL_w16ProjectionD9Device74_left 66 26 30 45707 193583 = (84931, 983916) := by decide +kernel
private theorem w16ProjectionD9Device74_left_2 : pluckerChunk 52 15 15 5 67 0 8 cML_w16ProjectionD9Device74_left rIL_w16ProjectionD9Device74_left 66 26 4 84931 983916 = (88615, 1129891) := by decide +kernel
private theorem w16ProjectionD9Device74_left_3 : pluckerChunk 52 15 15 5 67 0 8 cML_w16ProjectionD9Device74_left rIL_w16ProjectionD9Device74_left 66 4 0 88615 1129891 = (88615, 1129891) := by decide +kernel
private theorem w16ProjectionD9Device74_left : pluckerUGFast 52 15 15 5 67 0 = (88615, 1129891) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device74_left root_w16ProjectionD9Device74_left cm_w16ProjectionD9Device74_left rl_w16ProjectionD9Device74_left
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device74_left_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device74_left_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device74_left_2]
  exact w16ProjectionD9Device74_left_3
theorem w16ProjectionD9Device74_ok : proved 2601 2750 w16ProjectionD9Device74 := by
  change skewCheck 2601 2750 319 0 ⟨38,52,15,15,5,1,92⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device74_count w16ProjectionD9Device74_rank w16ProjectionD9Device74_left w16ProjectionD9Device74_right (by decide +kernel)

def w16ProjectionD9Device75 : Device := ⟨⟨35,48,14,14,5,0,66⟩, 319, 0⟩
private theorem w16ProjectionD9Device75_count : triStatsFast 48 14 14 5 = (2520, 68965, 21800) := by decide +kernel
private theorem w16ProjectionD9Device75_rank_0 : triRankChunk 35 14 14 5 49 0 0 = 26280 := by decide +kernel
private theorem w16ProjectionD9Device75_rank : triRankFastB 35 48 14 14 5 = 26280 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device75_rank_0
private def cML_w16ProjectionD9Device75_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w16ProjectionD9Device75_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w16ProjectionD9Device75_right : cFastB 14 14 5 62 14 14 = 60 := by decide +kernel
private theorem root_w16ProjectionD9Device75_right : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w16ProjectionD9Device75_right : buildCMid 14 14 5 62 (nmin (48 + 1) 14) 0 = cML_w16ProjectionD9Device75_right := by decide +kernel
private theorem rl_w16ProjectionD9Device75_right : buildRInf 0 60 200 1 = rIL_w16ProjectionD9Device75_right := by decide +kernel
private theorem w16ProjectionD9Device75_right_0 : pluckerChunk 48 14 14 5 62 0 7 cML_w16ProjectionD9Device75_right rIL_w16ProjectionD9Device75_right 60 26 50 0 0 = (38938, 173030) := by decide +kernel
private theorem w16ProjectionD9Device75_right_1 : pluckerChunk 48 14 14 5 62 0 7 cML_w16ProjectionD9Device75_right rIL_w16ProjectionD9Device75_right 60 26 24 38938 173030 = (67600, 761086) := by decide +kernel
private theorem w16ProjectionD9Device75_right_2 : pluckerChunk 48 14 14 5 62 0 7 cML_w16ProjectionD9Device75_right rIL_w16ProjectionD9Device75_right 60 24 0 67600 761086 = (68845, 809997) := by decide +kernel
private theorem w16ProjectionD9Device75_right : pluckerUGFast 48 14 14 5 62 0 = (68845, 809997) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device75_right root_w16ProjectionD9Device75_right cm_w16ProjectionD9Device75_right rl_w16ProjectionD9Device75_right
  rw [show 14 + 62 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device75_right_0]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device75_right_1]
  exact w16ProjectionD9Device75_right_2
private def cML_w16ProjectionD9Device75_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w16ProjectionD9Device75_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w16ProjectionD9Device75_left : cFastB 14 14 5 62 14 14 = 60 := by decide +kernel
private theorem root_w16ProjectionD9Device75_left : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w16ProjectionD9Device75_left : buildCMid 14 14 5 62 (nmin (48 + 1) 14) 0 = cML_w16ProjectionD9Device75_left := by decide +kernel
private theorem rl_w16ProjectionD9Device75_left : buildRInf 0 60 200 1 = rIL_w16ProjectionD9Device75_left := by decide +kernel
private theorem w16ProjectionD9Device75_left_0 : pluckerChunk 48 14 14 5 62 0 7 cML_w16ProjectionD9Device75_left rIL_w16ProjectionD9Device75_left 60 26 50 0 0 = (38938, 173030) := by decide +kernel
private theorem w16ProjectionD9Device75_left_1 : pluckerChunk 48 14 14 5 62 0 7 cML_w16ProjectionD9Device75_left rIL_w16ProjectionD9Device75_left 60 26 24 38938 173030 = (67600, 761086) := by decide +kernel
private theorem w16ProjectionD9Device75_left_2 : pluckerChunk 48 14 14 5 62 0 7 cML_w16ProjectionD9Device75_left rIL_w16ProjectionD9Device75_left 60 24 0 67600 761086 = (68845, 809997) := by decide +kernel
private theorem w16ProjectionD9Device75_left : pluckerUGFast 48 14 14 5 62 0 = (68845, 809997) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device75_left root_w16ProjectionD9Device75_left cm_w16ProjectionD9Device75_left rl_w16ProjectionD9Device75_left
  rw [show 14 + 62 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device75_left_0]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device75_left_1]
  exact w16ProjectionD9Device75_left_2
theorem w16ProjectionD9Device75_ok : proved 2601 2750 w16ProjectionD9Device75 := by
  change skewCheck 2601 2750 319 0 ⟨35,48,14,14,5,0,66⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device75_count w16ProjectionD9Device75_rank w16ProjectionD9Device75_left w16ProjectionD9Device75_right (by decide +kernel)

def w16ProjectionD9Device76 : Device := ⟨⟨33,45,13,13,5,0,80⟩, 319, 0⟩
private theorem w16ProjectionD9Device76_count : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel
private theorem w16ProjectionD9Device76_rank_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
private theorem w16ProjectionD9Device76_rank : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device76_rank_0
private def cML_w16ProjectionD9Device76_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_w16ProjectionD9Device76_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_w16ProjectionD9Device76_right : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_w16ProjectionD9Device76_right : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_w16ProjectionD9Device76_right : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_w16ProjectionD9Device76_right := by decide +kernel
private theorem rl_w16ProjectionD9Device76_right : buildRInf 0 54 200 1 = rIL_w16ProjectionD9Device76_right := by decide +kernel
private theorem w16ProjectionD9Device76_right_0 : pluckerChunk 45 13 13 5 58 0 7 cML_w16ProjectionD9Device76_right rIL_w16ProjectionD9Device76_right 54 26 45 0 0 = (33396, 156656) := by decide +kernel
private theorem w16ProjectionD9Device76_right_1 : pluckerChunk 45 13 13 5 58 0 7 cML_w16ProjectionD9Device76_right rIL_w16ProjectionD9Device76_right 54 26 19 33396 156656 = (54302, 592623) := by decide +kernel
private theorem w16ProjectionD9Device76_right_2 : pluckerChunk 45 13 13 5 58 0 7 cML_w16ProjectionD9Device76_right rIL_w16ProjectionD9Device76_right 54 19 0 54302 592623 = (54628, 605457) := by decide +kernel
private theorem w16ProjectionD9Device76_right : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device76_right root_w16ProjectionD9Device76_right cm_w16ProjectionD9Device76_right rl_w16ProjectionD9Device76_right
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device76_right_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device76_right_1]
  exact w16ProjectionD9Device76_right_2
private def cML_w16ProjectionD9Device76_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_w16ProjectionD9Device76_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_w16ProjectionD9Device76_left : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_w16ProjectionD9Device76_left : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_w16ProjectionD9Device76_left : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_w16ProjectionD9Device76_left := by decide +kernel
private theorem rl_w16ProjectionD9Device76_left : buildRInf 0 54 200 1 = rIL_w16ProjectionD9Device76_left := by decide +kernel
private theorem w16ProjectionD9Device76_left_0 : pluckerChunk 45 13 13 5 58 0 7 cML_w16ProjectionD9Device76_left rIL_w16ProjectionD9Device76_left 54 26 45 0 0 = (33396, 156656) := by decide +kernel
private theorem w16ProjectionD9Device76_left_1 : pluckerChunk 45 13 13 5 58 0 7 cML_w16ProjectionD9Device76_left rIL_w16ProjectionD9Device76_left 54 26 19 33396 156656 = (54302, 592623) := by decide +kernel
private theorem w16ProjectionD9Device76_left_2 : pluckerChunk 45 13 13 5 58 0 7 cML_w16ProjectionD9Device76_left rIL_w16ProjectionD9Device76_left 54 19 0 54302 592623 = (54628, 605457) := by decide +kernel
private theorem w16ProjectionD9Device76_left : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device76_left root_w16ProjectionD9Device76_left cm_w16ProjectionD9Device76_left rl_w16ProjectionD9Device76_left
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device76_left_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device76_left_1]
  exact w16ProjectionD9Device76_left_2
theorem w16ProjectionD9Device76_ok : proved 2601 2750 w16ProjectionD9Device76 := by
  change skewCheck 2601 2750 319 0 ⟨33,45,13,13,5,0,80⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device76_count w16ProjectionD9Device76_rank w16ProjectionD9Device76_left w16ProjectionD9Device76_right (by decide +kernel)

def w16ProjectionD9Device77 : Device := ⟨⟨35,48,13,13,4,0,121⟩, 319, 0⟩
private theorem w16ProjectionD9Device77_count : triStatsFast 48 13 13 4 = (2125, 57650, 16700) := by decide +kernel
private theorem w16ProjectionD9Device77_rank_0 : triRankChunk 35 13 13 4 49 0 0 = 22450 := by decide +kernel
private theorem w16ProjectionD9Device77_rank : triRankFastB 35 48 13 13 4 = 22450 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device77_rank_0
private def cML_w16ProjectionD9Device77_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 44, 47, 49]
private def rIL_w16ProjectionD9Device77_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_w16ProjectionD9Device77_right : cFastB 13 13 4 61 13 13 = 50 := by decide +kernel
private theorem root_w16ProjectionD9Device77_right : Nat.sqrt 50 = 7 := by decide +kernel
private theorem cm_w16ProjectionD9Device77_right : buildCMid 13 13 4 61 (nmin (48 + 1) 13) 0 = cML_w16ProjectionD9Device77_right := by decide +kernel
private theorem rl_w16ProjectionD9Device77_right : buildRInf 0 50 200 1 = rIL_w16ProjectionD9Device77_right := by decide +kernel
private theorem w16ProjectionD9Device77_right_0 : pluckerChunk 48 13 13 4 61 0 7 cML_w16ProjectionD9Device77_right rIL_w16ProjectionD9Device77_right 50 26 48 0 0 = (33909, 165766) := by decide +kernel
private theorem w16ProjectionD9Device77_right_1 : pluckerChunk 48 13 13 4 61 0 7 cML_w16ProjectionD9Device77_right rIL_w16ProjectionD9Device77_right 50 26 22 33909 165766 = (56618, 660768) := by decide +kernel
private theorem w16ProjectionD9Device77_right_2 : pluckerChunk 48 13 13 4 61 0 7 cML_w16ProjectionD9Device77_right rIL_w16ProjectionD9Device77_right 50 22 0 56618 660768 = (57373, 691329) := by decide +kernel
private theorem w16ProjectionD9Device77_right : pluckerUGFast 48 13 13 4 61 0 = (57373, 691329) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device77_right root_w16ProjectionD9Device77_right cm_w16ProjectionD9Device77_right rl_w16ProjectionD9Device77_right
  rw [show 13 + 61 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device77_right_0]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device77_right_1]
  exact w16ProjectionD9Device77_right_2
private def cML_w16ProjectionD9Device77_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 44, 47, 49]
private def rIL_w16ProjectionD9Device77_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_w16ProjectionD9Device77_left : cFastB 13 13 4 61 13 13 = 50 := by decide +kernel
private theorem root_w16ProjectionD9Device77_left : Nat.sqrt 50 = 7 := by decide +kernel
private theorem cm_w16ProjectionD9Device77_left : buildCMid 13 13 4 61 (nmin (48 + 1) 13) 0 = cML_w16ProjectionD9Device77_left := by decide +kernel
private theorem rl_w16ProjectionD9Device77_left : buildRInf 0 50 200 1 = rIL_w16ProjectionD9Device77_left := by decide +kernel
private theorem w16ProjectionD9Device77_left_0 : pluckerChunk 48 13 13 4 61 0 7 cML_w16ProjectionD9Device77_left rIL_w16ProjectionD9Device77_left 50 26 48 0 0 = (33909, 165766) := by decide +kernel
private theorem w16ProjectionD9Device77_left_1 : pluckerChunk 48 13 13 4 61 0 7 cML_w16ProjectionD9Device77_left rIL_w16ProjectionD9Device77_left 50 26 22 33909 165766 = (56618, 660768) := by decide +kernel
private theorem w16ProjectionD9Device77_left_2 : pluckerChunk 48 13 13 4 61 0 7 cML_w16ProjectionD9Device77_left rIL_w16ProjectionD9Device77_left 50 22 0 56618 660768 = (57373, 691329) := by decide +kernel
private theorem w16ProjectionD9Device77_left : pluckerUGFast 48 13 13 4 61 0 = (57373, 691329) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device77_left root_w16ProjectionD9Device77_left cm_w16ProjectionD9Device77_left rl_w16ProjectionD9Device77_left
  rw [show 13 + 61 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device77_left_0]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device77_left_1]
  exact w16ProjectionD9Device77_left_2
theorem w16ProjectionD9Device77_ok : proved 2601 2750 w16ProjectionD9Device77 := by
  change skewCheck 2601 2750 319 0 ⟨35,48,13,13,4,0,121⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device77_count w16ProjectionD9Device77_rank w16ProjectionD9Device77_left w16ProjectionD9Device77_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece10

section BundlePiece11

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD9Device78 : Device := ⟨⟨33,45,12,12,4,0,180⟩, 319, 0⟩
private theorem w16ProjectionD9Device78_count : triStatsFast 45 12 12 4 = (1800, 45705, 13210) := by decide +kernel
private theorem w16ProjectionD9Device78_rank_0 : triRankChunk 33 12 12 4 46 0 0 = 18115 := by decide +kernel
private theorem w16ProjectionD9Device78_rank : triRankFastB 33 45 12 12 4 = 18115 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device78_rank_0
private def cML_w16ProjectionD9Device78_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_w16ProjectionD9Device78_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_w16ProjectionD9Device78_right : cFastB 12 12 4 57 12 12 = 45 := by decide +kernel
private theorem root_w16ProjectionD9Device78_right : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_w16ProjectionD9Device78_right : buildCMid 12 12 4 57 (nmin (45 + 1) 12) 0 = cML_w16ProjectionD9Device78_right := by decide +kernel
private theorem rl_w16ProjectionD9Device78_right : buildRInf 0 45 200 1 = rIL_w16ProjectionD9Device78_right := by decide +kernel
private theorem w16ProjectionD9Device78_right_0 : pluckerChunk 45 12 12 4 57 0 6 cML_w16ProjectionD9Device78_right rIL_w16ProjectionD9Device78_right 45 26 43 0 0 = (28983, 149259) := by decide +kernel
private theorem w16ProjectionD9Device78_right_1 : pluckerChunk 45 12 12 4 57 0 6 cML_w16ProjectionD9Device78_right rIL_w16ProjectionD9Device78_right 45 26 17 28983 149259 = (45430, 511318) := by decide +kernel
private theorem w16ProjectionD9Device78_right_2 : pluckerChunk 45 12 12 4 57 0 6 cML_w16ProjectionD9Device78_right rIL_w16ProjectionD9Device78_right 45 17 0 45430 511318 = (45591, 517846) := by decide +kernel
private theorem w16ProjectionD9Device78_right : pluckerUGFast 45 12 12 4 57 0 = (45591, 517846) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device78_right root_w16ProjectionD9Device78_right cm_w16ProjectionD9Device78_right rl_w16ProjectionD9Device78_right
  rw [show 12 + 57 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device78_right_0]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device78_right_1]
  exact w16ProjectionD9Device78_right_2
private def cML_w16ProjectionD9Device78_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_w16ProjectionD9Device78_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_w16ProjectionD9Device78_left : cFastB 12 12 4 57 12 12 = 45 := by decide +kernel
private theorem root_w16ProjectionD9Device78_left : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_w16ProjectionD9Device78_left : buildCMid 12 12 4 57 (nmin (45 + 1) 12) 0 = cML_w16ProjectionD9Device78_left := by decide +kernel
private theorem rl_w16ProjectionD9Device78_left : buildRInf 0 45 200 1 = rIL_w16ProjectionD9Device78_left := by decide +kernel
private theorem w16ProjectionD9Device78_left_0 : pluckerChunk 45 12 12 4 57 0 6 cML_w16ProjectionD9Device78_left rIL_w16ProjectionD9Device78_left 45 26 43 0 0 = (28983, 149259) := by decide +kernel
private theorem w16ProjectionD9Device78_left_1 : pluckerChunk 45 12 12 4 57 0 6 cML_w16ProjectionD9Device78_left rIL_w16ProjectionD9Device78_left 45 26 17 28983 149259 = (45430, 511318) := by decide +kernel
private theorem w16ProjectionD9Device78_left_2 : pluckerChunk 45 12 12 4 57 0 6 cML_w16ProjectionD9Device78_left rIL_w16ProjectionD9Device78_left 45 17 0 45430 511318 = (45591, 517846) := by decide +kernel
private theorem w16ProjectionD9Device78_left : pluckerUGFast 45 12 12 4 57 0 = (45591, 517846) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device78_left root_w16ProjectionD9Device78_left cm_w16ProjectionD9Device78_left rl_w16ProjectionD9Device78_left
  rw [show 12 + 57 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device78_left_0]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device78_left_1]
  exact w16ProjectionD9Device78_left_2
theorem w16ProjectionD9Device78_ok : proved 2601 2750 w16ProjectionD9Device78 := by
  change skewCheck 2601 2750 319 0 ⟨33,45,12,12,4,0,180⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device78_count w16ProjectionD9Device78_rank w16ProjectionD9Device78_left w16ProjectionD9Device78_right (by decide +kernel)

def w16ProjectionD9Device79 : Device := ⟨⟨47,64,19,19,7,8,241⟩, 319, 0⟩
private theorem w16ProjectionD9Device79_count : triStatsFast 64 19 19 7 = (5772, 211120, 68372) := by decide +kernel
private theorem w16ProjectionD9Device79_rank_0 : triRankChunk 47 19 19 7 65 0 0 = 80835 := by decide +kernel
private theorem w16ProjectionD9Device79_rank : triRankFastB 47 64 19 19 7 = 80835 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device79_rank_0
private def cML_w16ProjectionD9Device79_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_w16ProjectionD9Device79_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102]
private theorem cMF_w16ProjectionD9Device79_right : cFastB 19 19 7 83 19 19 = 104 := by decide +kernel
private theorem root_w16ProjectionD9Device79_right : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_w16ProjectionD9Device79_right : buildCMid 19 19 7 83 (nmin (64 + 1) 19) 0 = cML_w16ProjectionD9Device79_right := by decide +kernel
private theorem rl_w16ProjectionD9Device79_right : buildRInf 8 104 200 1 = rIL_w16ProjectionD9Device79_right := by decide +kernel
private theorem w16ProjectionD9Device79_right_0 : pluckerChunk 64 19 19 7 83 8 10 cML_w16ProjectionD9Device79_right rIL_w16ProjectionD9Device79_right 104 26 76 0 0 = (64150, 776995) := by decide +kernel
private theorem w16ProjectionD9Device79_right_1 : pluckerChunk 64 19 19 7 83 8 10 cML_w16ProjectionD9Device79_right rIL_w16ProjectionD9Device79_right 104 26 50 64150 776995 = (131464, 2699877) := by decide +kernel
private theorem w16ProjectionD9Device79_right_2 : pluckerChunk 64 19 19 7 83 8 10 cML_w16ProjectionD9Device79_right rIL_w16ProjectionD9Device79_right 104 26 24 131464 2699877 = (139235, 3079209) := by decide +kernel
private theorem w16ProjectionD9Device79_right_3 : pluckerChunk 64 19 19 7 83 8 10 cML_w16ProjectionD9Device79_right rIL_w16ProjectionD9Device79_right 104 24 0 139235 3079209 = (139235, 3079209) := by decide +kernel
private theorem w16ProjectionD9Device79_right : pluckerUGFast 64 19 19 7 83 8 = (139235, 3079209) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device79_right root_w16ProjectionD9Device79_right cm_w16ProjectionD9Device79_right rl_w16ProjectionD9Device79_right
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device79_right_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device79_right_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device79_right_2]
  exact w16ProjectionD9Device79_right_3
private def cML_w16ProjectionD9Device79_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_w16ProjectionD9Device79_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100]
private theorem cMF_w16ProjectionD9Device79_left : cFastB 19 19 7 83 19 19 = 104 := by decide +kernel
private theorem root_w16ProjectionD9Device79_left : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_w16ProjectionD9Device79_left : buildCMid 19 19 7 83 (nmin (64 + 1) 19) 0 = cML_w16ProjectionD9Device79_left := by decide +kernel
private theorem rl_w16ProjectionD9Device79_left : buildRInf 0 104 200 1 = rIL_w16ProjectionD9Device79_left := by decide +kernel
private theorem w16ProjectionD9Device79_left_0 : pluckerChunk 64 19 19 7 83 0 10 cML_w16ProjectionD9Device79_left rIL_w16ProjectionD9Device79_left 104 26 76 0 0 = (76838, 259485) := by decide +kernel
private theorem w16ProjectionD9Device79_left_1 : pluckerChunk 64 19 19 7 83 0 10 cML_w16ProjectionD9Device79_left rIL_w16ProjectionD9Device79_left 104 26 50 76838 259485 = (178033, 1944020) := by decide +kernel
private theorem w16ProjectionD9Device79_left_2 : pluckerChunk 64 19 19 7 83 0 10 cML_w16ProjectionD9Device79_left rIL_w16ProjectionD9Device79_left 104 26 24 178033 1944020 = (210503, 3222656) := by decide +kernel
private theorem w16ProjectionD9Device79_left_3 : pluckerChunk 64 19 19 7 83 0 10 cML_w16ProjectionD9Device79_left rIL_w16ProjectionD9Device79_left 104 24 0 210503 3222656 = (210752, 3237297) := by decide +kernel
private theorem w16ProjectionD9Device79_left : pluckerUGFast 64 19 19 7 83 0 = (210752, 3237297) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device79_left root_w16ProjectionD9Device79_left cm_w16ProjectionD9Device79_left rl_w16ProjectionD9Device79_left
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device79_left_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device79_left_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device79_left_2]
  exact w16ProjectionD9Device79_left_3
theorem w16ProjectionD9Device79_ok : proved 2601 2750 w16ProjectionD9Device79 := by
  change skewCheck 2601 2750 319 0 ⟨47,64,19,19,7,8,241⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device79_count w16ProjectionD9Device79_rank w16ProjectionD9Device79_left w16ProjectionD9Device79_right (by decide +kernel)

def w16ProjectionD9Device80 : Device := ⟨⟨43,59,17,17,6,5,215⟩, 319, 0⟩
private theorem w16ProjectionD9Device80_count : triStatsFast 59 17 17 6 = (4326, 145334, 45528) := by decide +kernel
private theorem w16ProjectionD9Device80_rank_0 : triRankChunk 43 17 17 6 60 0 0 = 55258 := by decide +kernel
private theorem w16ProjectionD9Device80_rank : triRankFastB 43 59 17 17 6 = 55258 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD9Device80_rank_0
private def cML_w16ProjectionD9Device80_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_w16ProjectionD9Device80_right : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem cMF_w16ProjectionD9Device80_right : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_w16ProjectionD9Device80_right : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_w16ProjectionD9Device80_right : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_w16ProjectionD9Device80_right := by decide +kernel
private theorem rl_w16ProjectionD9Device80_right : buildRInf 5 84 200 1 = rIL_w16ProjectionD9Device80_right := by decide +kernel
private theorem w16ProjectionD9Device80_right_0 : pluckerChunk 59 17 17 6 76 5 9 cML_w16ProjectionD9Device80_right rIL_w16ProjectionD9Device80_right 84 26 67 0 0 = (54416, 524182) := by decide +kernel
private theorem w16ProjectionD9Device80_right_1 : pluckerChunk 59 17 17 6 76 5 9 cML_w16ProjectionD9Device80_right rIL_w16ProjectionD9Device80_right 84 26 41 54416 524182 = (103296, 1832944) := by decide +kernel
private theorem w16ProjectionD9Device80_right_2 : pluckerChunk 59 17 17 6 76 5 9 cML_w16ProjectionD9Device80_right rIL_w16ProjectionD9Device80_right 84 26 15 103296 1832944 = (107322, 2020042) := by decide +kernel
private theorem w16ProjectionD9Device80_right_3 : pluckerChunk 59 17 17 6 76 5 9 cML_w16ProjectionD9Device80_right rIL_w16ProjectionD9Device80_right 84 15 0 107322 2020042 = (107322, 2020042) := by decide +kernel
private theorem w16ProjectionD9Device80_right : pluckerUGFast 59 17 17 6 76 5 = (107322, 2020042) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device80_right root_w16ProjectionD9Device80_right cm_w16ProjectionD9Device80_right rl_w16ProjectionD9Device80_right
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device80_right_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device80_right_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device80_right_2]
  exact w16ProjectionD9Device80_right_3
private def cML_w16ProjectionD9Device80_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_w16ProjectionD9Device80_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w16ProjectionD9Device80_left : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_w16ProjectionD9Device80_left : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_w16ProjectionD9Device80_left : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_w16ProjectionD9Device80_left := by decide +kernel
private theorem rl_w16ProjectionD9Device80_left : buildRInf 0 84 200 1 = rIL_w16ProjectionD9Device80_left := by decide +kernel
private theorem w16ProjectionD9Device80_left_0 : pluckerChunk 59 17 17 6 76 0 9 cML_w16ProjectionD9Device80_left rIL_w16ProjectionD9Device80_left 84 26 67 0 0 = (62104, 232448) := by decide +kernel
private theorem w16ProjectionD9Device80_left_1 : pluckerChunk 59 17 17 6 76 0 9 cML_w16ProjectionD9Device80_left rIL_w16ProjectionD9Device80_left 84 26 41 62104 232448 = (130234, 1492977) := by decide +kernel
private theorem w16ProjectionD9Device80_left_2 : pluckerChunk 59 17 17 6 76 0 9 cML_w16ProjectionD9Device80_left rIL_w16ProjectionD9Device80_left 84 26 15 130234 1492977 = (144994, 2080789) := by decide +kernel
private theorem w16ProjectionD9Device80_left_3 : pluckerChunk 59 17 17 6 76 0 9 cML_w16ProjectionD9Device80_left rIL_w16ProjectionD9Device80_left 84 15 0 144994 2080789 = (144994, 2080789) := by decide +kernel
private theorem w16ProjectionD9Device80_left : pluckerUGFast 59 17 17 6 76 0 = (144994, 2080789) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD9Device80_left root_w16ProjectionD9Device80_left cm_w16ProjectionD9Device80_left rl_w16ProjectionD9Device80_left
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device80_left_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device80_left_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD9Device80_left_2]
  exact w16ProjectionD9Device80_left_3
theorem w16ProjectionD9Device80_ok : proved 2601 2750 w16ProjectionD9Device80 := by
  change skewCheck 2601 2750 319 0 ⟨43,59,17,17,6,5,215⟩ = true
  exact skewCheck_of_vals w16ProjectionD9Device80_count w16ProjectionD9Device80_rank w16ProjectionD9Device80_left w16ProjectionD9Device80_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece11
