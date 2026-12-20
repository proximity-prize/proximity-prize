import ProximityPrize.SubmissionLower.Device7039

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper3101ProjectionD11Device1 : Device := ⟨⟨112,154,43,43,14,28,346⟩, 8500000, 14⟩
private theorem upper3101ProjectionD11Device1_count : triStatsFast 154 43 43 14 = (60075, 5250525, 1595265) := by decide +kernel
private theorem upper3101ProjectionD11Device1_rank_0 : triRankChunk 112 43 43 14 70 85 0 = 265650 := by decide +kernel
private theorem upper3101ProjectionD11Device1_rank_1 : triRankChunk 112 43 43 14 70 15 265650 = 1912030 := by decide +kernel
private theorem upper3101ProjectionD11Device1_rank_2 : triRankChunk 112 43 43 14 15 0 1912030 = 1981050 := by decide +kernel
private theorem upper3101ProjectionD11Device1_rank : triRankFastB 112 154 43 43 14 = 1981050 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 70 + 85 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device1_rank_0]
  rw [show 85 = 70 + 15 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device1_rank_1]
  exact upper3101ProjectionD11Device1_rank_2
private def cML_upper3101ProjectionD11Device1_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 300, 315, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_upper3101ProjectionD11Device1_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432]
private theorem cMF_upper3101ProjectionD11Device1_right : cFastB 43 43 14 197 43 43 = 450 := by decide +kernel
private theorem root_upper3101ProjectionD11Device1_right : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device1_right : buildCMid 43 43 14 197 (nmin (154 + 1) 43) 0 = cML_upper3101ProjectionD11Device1_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device1_right : buildRInf 28 450 200 1 = rIL_upper3101ProjectionD11Device1_right := by decide +kernel
private theorem upper3101ProjectionD11Device1_right_0 : pluckerChunk 154 43 43 14 197 28 21 cML_upper3101ProjectionD11Device1_right rIL_upper3101ProjectionD11Device1_right 450 26 214 0 0 = (198611, 6124803) := by decide +kernel
private theorem upper3101ProjectionD11Device1_right_1 : pluckerChunk 154 43 43 14 197 28 21 cML_upper3101ProjectionD11Device1_right rIL_upper3101ProjectionD11Device1_right 450 26 188 198611 6124803 = (1141685, 39630128) := by decide +kernel
private theorem upper3101ProjectionD11Device1_right_2 : pluckerChunk 154 43 43 14 197 28 21 cML_upper3101ProjectionD11Device1_right rIL_upper3101ProjectionD11Device1_right 450 26 162 1141685 39630128 = (2046407, 90143279) := by decide +kernel
private theorem upper3101ProjectionD11Device1_right_3 : pluckerChunk 154 43 43 14 197 28 21 cML_upper3101ProjectionD11Device1_right rIL_upper3101ProjectionD11Device1_right 450 26 136 2046407 90143279 = (2646929, 139182074) := by decide +kernel
private theorem upper3101ProjectionD11Device1_right_4 : pluckerChunk 154 43 43 14 197 28 21 cML_upper3101ProjectionD11Device1_right rIL_upper3101ProjectionD11Device1_right 450 26 110 2646929 139182074 = (2943267, 170929250) := by decide +kernel
private theorem upper3101ProjectionD11Device1_right_5 : pluckerChunk 154 43 43 14 197 28 21 cML_upper3101ProjectionD11Device1_right rIL_upper3101ProjectionD11Device1_right 450 26 84 2943267 170929250 = (2984927, 176351421) := by decide +kernel
private theorem upper3101ProjectionD11Device1_right_6 : pluckerChunk 154 43 43 14 197 28 21 cML_upper3101ProjectionD11Device1_right rIL_upper3101ProjectionD11Device1_right 450 26 58 2984927 176351421 = (2984927, 176351421) := by decide +kernel
private theorem upper3101ProjectionD11Device1_right_7 : pluckerChunk 154 43 43 14 197 28 21 cML_upper3101ProjectionD11Device1_right rIL_upper3101ProjectionD11Device1_right 450 26 32 2984927 176351421 = (2984927, 176351421) := by decide +kernel
private theorem upper3101ProjectionD11Device1_right_8 : pluckerChunk 154 43 43 14 197 28 21 cML_upper3101ProjectionD11Device1_right rIL_upper3101ProjectionD11Device1_right 450 26 6 2984927 176351421 = (2984927, 176351421) := by decide +kernel
private theorem upper3101ProjectionD11Device1_right_9 : pluckerChunk 154 43 43 14 197 28 21 cML_upper3101ProjectionD11Device1_right rIL_upper3101ProjectionD11Device1_right 450 6 0 2984927 176351421 = (2984927, 176351421) := by decide +kernel
private theorem upper3101ProjectionD11Device1_right : pluckerUGFast 154 43 43 14 197 28 = (2984927, 176351421) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device1_right root_upper3101ProjectionD11Device1_right cm_upper3101ProjectionD11Device1_right rl_upper3101ProjectionD11Device1_right
  rw [show 43 + 197 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device1_right_0]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device1_right_1]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device1_right_2]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device1_right_3]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device1_right_4]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device1_right_5]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device1_right_6]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device1_right_7]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device1_right_8]
  exact upper3101ProjectionD11Device1_right_9
private def cML_upper3101ProjectionD11Device1_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 300, 315, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_upper3101ProjectionD11Device1_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441]
private theorem cMF_upper3101ProjectionD11Device1_left : cFastB 43 43 14 197 43 43 = 450 := by decide +kernel
private theorem root_upper3101ProjectionD11Device1_left : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device1_left : buildCMid 43 43 14 197 (nmin (154 + 1) 43) 0 = cML_upper3101ProjectionD11Device1_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device1_left : buildRInf 14 450 200 1 = rIL_upper3101ProjectionD11Device1_left := by decide +kernel
private theorem upper3101ProjectionD11Device1_left_0 : pluckerChunk 154 43 43 14 197 14 21 cML_upper3101ProjectionD11Device1_left rIL_upper3101ProjectionD11Device1_left 450 26 214 0 0 = (222817, 3751243) := by decide +kernel
private theorem upper3101ProjectionD11Device1_left_1 : pluckerChunk 154 43 43 14 197 14 21 cML_upper3101ProjectionD11Device1_left rIL_upper3101ProjectionD11Device1_left 450 26 188 222817 3751243 = (1298715, 26781445) := by decide +kernel
private theorem upper3101ProjectionD11Device1_left_2 : pluckerChunk 154 43 43 14 197 14 21 cML_upper3101ProjectionD11Device1_left rIL_upper3101ProjectionD11Device1_left 450 26 162 1298715 26781445 = (2372692, 71232853) := by decide +kernel
private theorem upper3101ProjectionD11Device1_left_3 : pluckerChunk 154 43 43 14 197 14 21 cML_upper3101ProjectionD11Device1_left rIL_upper3101ProjectionD11Device1_left 450 26 136 2372692 71232853 = (3142474, 123011008) := by decide +kernel
private theorem upper3101ProjectionD11Device1_left_4 : pluckerChunk 154 43 43 14 197 14 21 cML_upper3101ProjectionD11Device1_left rIL_upper3101ProjectionD11Device1_left 450 26 110 3142474 123011008 = (3608056, 166297927) := by decide +kernel
private theorem upper3101ProjectionD11Device1_left_5 : pluckerChunk 154 43 43 14 197 14 21 cML_upper3101ProjectionD11Device1_left rIL_upper3101ProjectionD11Device1_left 450 26 84 3608056 166297927 = (3773534, 185775174) := by decide +kernel
private theorem upper3101ProjectionD11Device1_left_6 : pluckerChunk 154 43 43 14 197 14 21 cML_upper3101ProjectionD11Device1_left rIL_upper3101ProjectionD11Device1_left 450 26 58 3773534 185775174 = (3778354, 186454352) := by decide +kernel
private theorem upper3101ProjectionD11Device1_left_7 : pluckerChunk 154 43 43 14 197 14 21 cML_upper3101ProjectionD11Device1_left rIL_upper3101ProjectionD11Device1_left 450 26 32 3778354 186454352 = (3778354, 186454352) := by decide +kernel
private theorem upper3101ProjectionD11Device1_left_8 : pluckerChunk 154 43 43 14 197 14 21 cML_upper3101ProjectionD11Device1_left rIL_upper3101ProjectionD11Device1_left 450 26 6 3778354 186454352 = (3778354, 186454352) := by decide +kernel
private theorem upper3101ProjectionD11Device1_left_9 : pluckerChunk 154 43 43 14 197 14 21 cML_upper3101ProjectionD11Device1_left rIL_upper3101ProjectionD11Device1_left 450 6 0 3778354 186454352 = (3778354, 186454352) := by decide +kernel
private theorem upper3101ProjectionD11Device1_left : pluckerUGFast 154 43 43 14 197 14 = (3778354, 186454352) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device1_left root_upper3101ProjectionD11Device1_left cm_upper3101ProjectionD11Device1_left rl_upper3101ProjectionD11Device1_left
  rw [show 43 + 197 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device1_left_0]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device1_left_1]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device1_left_2]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device1_left_3]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device1_left_4]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device1_left_5]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device1_left_6]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device1_left_7]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device1_left_8]
  exact upper3101ProjectionD11Device1_left_9
theorem upper3101ProjectionD11Device1_ok : proved 3101 3200 upper3101ProjectionD11Device1 := by
  change skewCheck 3101 3200 8500000 14 ⟨112,154,43,43,14,28,346⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device1_count upper3101ProjectionD11Device1_rank upper3101ProjectionD11Device1_left upper3101ProjectionD11Device1_right (by decide +kernel)

def upper3101ProjectionD11Device2 : Device := ⟨⟨107,147,41,41,17,24,290⟩, 25000000, 17⟩
private theorem upper3101ProjectionD11Device2_count : triStatsFast 147 41 41 17 = (57375, 4787400, 1504815) := by decide +kernel
private theorem upper3101ProjectionD11Device2_rank_0 : triRankChunk 107 41 41 17 70 78 0 = 281834 := by decide +kernel
private theorem upper3101ProjectionD11Device2_rank_1 : triRankChunk 107 41 41 17 70 8 281834 = 1795044 := by decide +kernel
private theorem upper3101ProjectionD11Device2_rank_2 : triRankChunk 107 41 41 17 8 0 1795044 = 1807254 := by decide +kernel
private theorem upper3101ProjectionD11Device2_rank : triRankFastB 107 147 41 41 17 = 1807254 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 70 + 78 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device2_rank_0]
  rw [show 78 = 70 + 8 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device2_rank_1]
  exact upper3101ProjectionD11Device2_rank_2
private def cML_upper3101ProjectionD11Device2_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_upper3101ProjectionD11Device2_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432]
private theorem cMF_upper3101ProjectionD11Device2_right : cFastB 41 41 17 188 41 41 = 450 := by decide +kernel
private theorem root_upper3101ProjectionD11Device2_right : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device2_right : buildCMid 41 41 17 188 (nmin (147 + 1) 41) 0 = cML_upper3101ProjectionD11Device2_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device2_right : buildRInf 24 450 200 1 = rIL_upper3101ProjectionD11Device2_right := by decide +kernel
private theorem upper3101ProjectionD11Device2_right_0 : pluckerChunk 147 41 41 17 188 24 21 cML_upper3101ProjectionD11Device2_right rIL_upper3101ProjectionD11Device2_right 450 26 203 0 0 = (193424, 5191276) := by decide +kernel
private theorem upper3101ProjectionD11Device2_right_1 : pluckerChunk 147 41 41 17 188 24 21 cML_upper3101ProjectionD11Device2_right rIL_upper3101ProjectionD11Device2_right 450 26 177 193424 5191276 = (1128244, 34813750) := by decide +kernel
private theorem upper3101ProjectionD11Device2_right_2 : pluckerChunk 147 41 41 17 188 24 21 cML_upper3101ProjectionD11Device2_right rIL_upper3101ProjectionD11Device2_right 450 26 151 1128244 34813750 = (1997866, 80660551) := by decide +kernel
private theorem upper3101ProjectionD11Device2_right_3 : pluckerChunk 147 41 41 17 188 24 21 cML_upper3101ProjectionD11Device2_right rIL_upper3101ProjectionD11Device2_right 450 26 125 1997866 80660551 = (2563288, 125032996) := by decide +kernel
private theorem upper3101ProjectionD11Device2_right_4 : pluckerChunk 147 41 41 17 188 24 21 cML_upper3101ProjectionD11Device2_right rIL_upper3101ProjectionD11Device2_right 450 26 99 2563288 125032996 = (2824660, 152128282) := by decide +kernel
private theorem upper3101ProjectionD11Device2_right_5 : pluckerChunk 147 41 41 17 188 24 21 cML_upper3101ProjectionD11Device2_right rIL_upper3101ProjectionD11Device2_right 450 26 73 2824660 152128282 = (2851570, 155519559) := by decide +kernel
private theorem upper3101ProjectionD11Device2_right_6 : pluckerChunk 147 41 41 17 188 24 21 cML_upper3101ProjectionD11Device2_right rIL_upper3101ProjectionD11Device2_right 450 26 47 2851570 155519559 = (2851570, 155519559) := by decide +kernel
private theorem upper3101ProjectionD11Device2_right_7 : pluckerChunk 147 41 41 17 188 24 21 cML_upper3101ProjectionD11Device2_right rIL_upper3101ProjectionD11Device2_right 450 26 21 2851570 155519559 = (2851570, 155519559) := by decide +kernel
private theorem upper3101ProjectionD11Device2_right_8 : pluckerChunk 147 41 41 17 188 24 21 cML_upper3101ProjectionD11Device2_right rIL_upper3101ProjectionD11Device2_right 450 21 0 2851570 155519559 = (2851570, 155519559) := by decide +kernel
private theorem upper3101ProjectionD11Device2_right : pluckerUGFast 147 41 41 17 188 24 = (2851570, 155519559) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device2_right root_upper3101ProjectionD11Device2_right cm_upper3101ProjectionD11Device2_right rl_upper3101ProjectionD11Device2_right
  rw [show 41 + 188 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device2_right_0]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device2_right_1]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device2_right_2]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device2_right_3]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device2_right_4]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device2_right_5]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device2_right_6]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device2_right_7]
  exact upper3101ProjectionD11Device2_right_8
private def cML_upper3101ProjectionD11Device2_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_upper3101ProjectionD11Device2_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441]
private theorem cMF_upper3101ProjectionD11Device2_left : cFastB 41 41 17 188 41 41 = 450 := by decide +kernel
private theorem root_upper3101ProjectionD11Device2_left : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device2_left : buildCMid 41 41 17 188 (nmin (147 + 1) 41) 0 = cML_upper3101ProjectionD11Device2_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device2_left : buildRInf 17 450 200 1 = rIL_upper3101ProjectionD11Device2_left := by decide +kernel
private theorem upper3101ProjectionD11Device2_left_0 : pluckerChunk 147 41 41 17 188 17 21 cML_upper3101ProjectionD11Device2_left rIL_upper3101ProjectionD11Device2_left 450 26 203 0 0 = (205527, 4077114) := by decide +kernel
private theorem upper3101ProjectionD11Device2_left_1 : pluckerChunk 147 41 41 17 188 17 21 cML_upper3101ProjectionD11Device2_left rIL_upper3101ProjectionD11Device2_left 450 26 177 205527 4077114 = (1208062, 28769327) := by decide +kernel
private theorem upper3101ProjectionD11Device2_left_2 : pluckerChunk 147 41 41 17 188 17 21 cML_upper3101ProjectionD11Device2_left rIL_upper3101ProjectionD11Device2_left 450 26 151 1208062 28769327 = (2161274, 72239286) := by decide +kernel
private theorem upper3101ProjectionD11Device2_left_3 : pluckerChunk 147 41 41 17 188 17 21 cML_upper3101ProjectionD11Device2_left rIL_upper3101ProjectionD11Device2_left 450 26 125 2161274 72239286 = (2810286, 118581569) := by decide +kernel
private theorem upper3101ProjectionD11Device2_left_4 : pluckerChunk 147 41 41 17 188 17 21 cML_upper3101ProjectionD11Device2_left rIL_upper3101ProjectionD11Device2_left 450 26 99 2810286 118581569 = (3155098, 151977755) := by decide +kernel
private theorem upper3101ProjectionD11Device2_left_5 : pluckerChunk 147 41 41 17 188 17 21 cML_upper3101ProjectionD11Device2_left rIL_upper3101ProjectionD11Device2_left 450 26 73 3155098 151977755 = (3224061, 160246063) := by decide +kernel
private theorem upper3101ProjectionD11Device2_left_6 : pluckerChunk 147 41 41 17 188 17 21 cML_upper3101ProjectionD11Device2_left rIL_upper3101ProjectionD11Device2_left 450 26 47 3224061 160246063 = (3224061, 160246063) := by decide +kernel
private theorem upper3101ProjectionD11Device2_left_7 : pluckerChunk 147 41 41 17 188 17 21 cML_upper3101ProjectionD11Device2_left rIL_upper3101ProjectionD11Device2_left 450 26 21 3224061 160246063 = (3224061, 160246063) := by decide +kernel
private theorem upper3101ProjectionD11Device2_left_8 : pluckerChunk 147 41 41 17 188 17 21 cML_upper3101ProjectionD11Device2_left rIL_upper3101ProjectionD11Device2_left 450 21 0 3224061 160246063 = (3224061, 160246063) := by decide +kernel
private theorem upper3101ProjectionD11Device2_left : pluckerUGFast 147 41 41 17 188 17 = (3224061, 160246063) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device2_left root_upper3101ProjectionD11Device2_left cm_upper3101ProjectionD11Device2_left rl_upper3101ProjectionD11Device2_left
  rw [show 41 + 188 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device2_left_0]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device2_left_1]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device2_left_2]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device2_left_3]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device2_left_4]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device2_left_5]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device2_left_6]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device2_left_7]
  exact upper3101ProjectionD11Device2_left_8
theorem upper3101ProjectionD11Device2_ok : proved 3101 3200 upper3101ProjectionD11Device2 := by
  change skewCheck 3101 3200 25000000 17 ⟨107,147,41,41,17,24,290⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device2_count upper3101ProjectionD11Device2_rank upper3101ProjectionD11Device2_left upper3101ProjectionD11Device2_right (by decide +kernel)

def upper3101ProjectionD11Device3 : Device := ⟨⟨96,132,36,36,14,22,369⟩, 25000000, 14⟩
private theorem upper3101ProjectionD11Device3_count : triStatsFast 132 36 36 14 = (39675, 2964815, 905855) := by decide +kernel
private theorem upper3101ProjectionD11Device3_rank_0 : triRankChunk 96 36 36 14 70 63 0 = 245461 := by decide +kernel
private theorem upper3101ProjectionD11Device3_rank_1 : triRankChunk 96 36 36 14 63 0 245461 = 1125675 := by decide +kernel
private theorem upper3101ProjectionD11Device3_rank : triRankFastB 96 132 36 36 14 = 1125675 := by
  apply triRankFastB_of_chunk
  rw [show 132 + 1 = 70 + 63 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device3_rank_0]
  exact upper3101ProjectionD11Device3_rank_1
private def cML_upper3101ProjectionD11Device3_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_upper3101ProjectionD11Device3_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331]
private theorem cMF_upper3101ProjectionD11Device3_right : cFastB 36 36 14 168 36 36 = 345 := by decide +kernel
private theorem root_upper3101ProjectionD11Device3_right : Nat.sqrt 345 = 18 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device3_right : buildCMid 36 36 14 168 (nmin (132 + 1) 36) 0 = cML_upper3101ProjectionD11Device3_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device3_right : buildRInf 22 345 200 1 = rIL_upper3101ProjectionD11Device3_right := by decide +kernel
private theorem upper3101ProjectionD11Device3_right_0 : pluckerChunk 132 36 36 14 168 22 18 cML_upper3101ProjectionD11Device3_right rIL_upper3101ProjectionD11Device3_right 345 26 178 0 0 = (170947, 4246689) := by decide +kernel
private theorem upper3101ProjectionD11Device3_right_1 : pluckerChunk 132 36 36 14 168 22 18 cML_upper3101ProjectionD11Device3_right rIL_upper3101ProjectionD11Device3_right 345 26 152 170947 4246689 = (853773, 25938525) := by decide +kernel
private theorem upper3101ProjectionD11Device3_right_2 : pluckerChunk 132 36 36 14 168 22 18 cML_upper3101ProjectionD11Device3_right rIL_upper3101ProjectionD11Device3_right 345 26 126 853773 25938525 = (1385642, 55227005) := by decide +kernel
private theorem upper3101ProjectionD11Device3_right_3 : pluckerChunk 132 36 36 14 168 22 18 cML_upper3101ProjectionD11Device3_right rIL_upper3101ProjectionD11Device3_right 345 26 100 1385642 55227005 = (1684291, 79288653) := by decide +kernel
private theorem upper3101ProjectionD11Device3_right_4 : pluckerChunk 132 36 36 14 168 22 18 cML_upper3101ProjectionD11Device3_right rIL_upper3101ProjectionD11Device3_right 345 26 74 1684291 79288653 = (1759720, 87121233) := by decide +kernel
private theorem upper3101ProjectionD11Device3_right_5 : pluckerChunk 132 36 36 14 168 22 18 cML_upper3101ProjectionD11Device3_right rIL_upper3101ProjectionD11Device3_right 345 26 48 1759720 87121233 = (1759734, 87123054) := by decide +kernel
private theorem upper3101ProjectionD11Device3_right_6 : pluckerChunk 132 36 36 14 168 22 18 cML_upper3101ProjectionD11Device3_right rIL_upper3101ProjectionD11Device3_right 345 26 22 1759734 87123054 = (1759734, 87123054) := by decide +kernel
private theorem upper3101ProjectionD11Device3_right_7 : pluckerChunk 132 36 36 14 168 22 18 cML_upper3101ProjectionD11Device3_right rIL_upper3101ProjectionD11Device3_right 345 22 0 1759734 87123054 = (1759734, 87123054) := by decide +kernel
private theorem upper3101ProjectionD11Device3_right : pluckerUGFast 132 36 36 14 168 22 = (1759734, 87123054) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device3_right root_upper3101ProjectionD11Device3_right cm_upper3101ProjectionD11Device3_right rl_upper3101ProjectionD11Device3_right
  rw [show 36 + 168 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device3_right_0]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device3_right_1]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device3_right_2]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device3_right_3]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device3_right_4]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device3_right_5]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device3_right_6]
  exact upper3101ProjectionD11Device3_right_7
private def cML_upper3101ProjectionD11Device3_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_upper3101ProjectionD11Device3_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335]
private theorem cMF_upper3101ProjectionD11Device3_left : cFastB 36 36 14 168 36 36 = 345 := by decide +kernel
private theorem root_upper3101ProjectionD11Device3_left : Nat.sqrt 345 = 18 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device3_left : buildCMid 36 36 14 168 (nmin (132 + 1) 36) 0 = cML_upper3101ProjectionD11Device3_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device3_left : buildRInf 14 345 200 1 = rIL_upper3101ProjectionD11Device3_left := by decide +kernel
private theorem upper3101ProjectionD11Device3_left_0 : pluckerChunk 132 36 36 14 168 14 18 cML_upper3101ProjectionD11Device3_left rIL_upper3101ProjectionD11Device3_left 345 26 178 0 0 = (184779, 3111681) := by decide +kernel
private theorem upper3101ProjectionD11Device3_left_1 : pluckerChunk 132 36 36 14 168 14 18 cML_upper3101ProjectionD11Device3_left rIL_upper3101ProjectionD11Device3_left 345 26 152 184779 3111681 = (933678, 20845357) := by decide +kernel
private theorem upper3101ProjectionD11Device3_left_2 : pluckerChunk 132 36 36 14 168 14 18 cML_upper3101ProjectionD11Device3_left rIL_upper3101ProjectionD11Device3_left 345 26 126 933678 20845357 = (1539023, 49259197) := by decide +kernel
private theorem upper3101ProjectionD11Device3_left_3 : pluckerChunk 132 36 36 14 168 14 18 cML_upper3101ProjectionD11Device3_left rIL_upper3101ProjectionD11Device3_left 345 26 100 1539023 49259197 = (1911148, 76266957) := by decide +kernel
private theorem upper3101ProjectionD11Device3_left_4 : pluckerChunk 132 36 36 14 168 14 18 cML_upper3101ProjectionD11Device3_left rIL_upper3101ProjectionD11Device3_left 345 26 74 1911148 76266957 = (2051349, 89875868) := by decide +kernel
private theorem upper3101ProjectionD11Device3_left_5 : pluckerChunk 132 36 36 14 168 14 18 cML_upper3101ProjectionD11Device3_left rIL_upper3101ProjectionD11Device3_left 345 26 48 2051349 89875868 = (2055893, 90417343) := by decide +kernel
private theorem upper3101ProjectionD11Device3_left_6 : pluckerChunk 132 36 36 14 168 14 18 cML_upper3101ProjectionD11Device3_left rIL_upper3101ProjectionD11Device3_left 345 26 22 2055893 90417343 = (2055893, 90417343) := by decide +kernel
private theorem upper3101ProjectionD11Device3_left_7 : pluckerChunk 132 36 36 14 168 14 18 cML_upper3101ProjectionD11Device3_left rIL_upper3101ProjectionD11Device3_left 345 22 0 2055893 90417343 = (2055893, 90417343) := by decide +kernel
private theorem upper3101ProjectionD11Device3_left : pluckerUGFast 132 36 36 14 168 14 = (2055893, 90417343) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device3_left root_upper3101ProjectionD11Device3_left cm_upper3101ProjectionD11Device3_left rl_upper3101ProjectionD11Device3_left
  rw [show 36 + 168 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device3_left_0]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device3_left_1]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device3_left_2]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device3_left_3]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device3_left_4]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device3_left_5]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device3_left_6]
  exact upper3101ProjectionD11Device3_left_7
theorem upper3101ProjectionD11Device3_ok : proved 3101 3200 upper3101ProjectionD11Device3 := by
  change skewCheck 3101 3200 25000000 14 ⟨96,132,36,36,14,22,369⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device3_count upper3101ProjectionD11Device3_rank upper3101ProjectionD11Device3_left upper3101ProjectionD11Device3_right (by decide +kernel)

def upper3101ProjectionD11Device4 : Device := ⟨⟨95,130,38,38,13,10,119⟩, 8500000, 13⟩
private theorem upper3101ProjectionD11Device4_count : triStatsFast 130 38 38 13 = (40768, 3024021, 962234) := by decide +kernel
private theorem upper3101ProjectionD11Device4_rank_0 : triRankChunk 95 38 38 13 70 61 0 = 277991 := by decide +kernel
private theorem upper3101ProjectionD11Device4_rank_1 : triRankChunk 95 38 38 13 61 0 277991 = 1139680 := by decide +kernel
private theorem upper3101ProjectionD11Device4_rank : triRankFastB 95 130 38 38 13 = 1139680 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 70 + 61 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device4_rank_0]
  exact upper3101ProjectionD11Device4_rank_1
private def cML_upper3101ProjectionD11Device4_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 273, 286, 298, 309, 319, 328, 336, 343, 349, 354, 358, 361, 363]
private def rIL_upper3101ProjectionD11Device4_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341]
private theorem cMF_upper3101ProjectionD11Device4_right : cFastB 38 38 13 168 38 38 = 364 := by decide +kernel
private theorem root_upper3101ProjectionD11Device4_right : Nat.sqrt 364 = 19 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device4_right : buildCMid 38 38 13 168 (nmin (130 + 1) 38) 0 = cML_upper3101ProjectionD11Device4_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device4_right : buildRInf 10 364 200 1 = rIL_upper3101ProjectionD11Device4_right := by decide +kernel
private theorem upper3101ProjectionD11Device4_right_0 : pluckerChunk 130 38 38 13 168 10 19 cML_upper3101ProjectionD11Device4_right rIL_upper3101ProjectionD11Device4_right 364 26 180 0 0 = (188237, 2416875) := by decide +kernel
private theorem upper3101ProjectionD11Device4_right_1 : pluckerChunk 130 38 38 13 168 10 19 cML_upper3101ProjectionD11Device4_right rIL_upper3101ProjectionD11Device4_right 364 26 154 188237 2416875 = (977363, 17256782) := by decide +kernel
private theorem upper3101ProjectionD11Device4_right_2 : pluckerChunk 130 38 38 13 168 10 19 cML_upper3101ProjectionD11Device4_right rIL_upper3101ProjectionD11Device4_right 364 26 128 977363 17256782 = (1645953, 44541494) := by decide +kernel
private theorem upper3101ProjectionD11Device4_right_3 : pluckerChunk 130 38 38 13 168 10 19 cML_upper3101ProjectionD11Device4_right rIL_upper3101ProjectionD11Device4_right 364 26 102 1645953 44541494 = (2068479, 72636054) := by decide +kernel
private theorem upper3101ProjectionD11Device4_right_4 : pluckerChunk 130 38 38 13 168 10 19 cML_upper3101ProjectionD11Device4_right rIL_upper3101ProjectionD11Device4_right 364 26 76 2068479 72636054 = (2245566, 88806313) := by decide +kernel
private theorem upper3101ProjectionD11Device4_right_5 : pluckerChunk 130 38 38 13 168 10 19 cML_upper3101ProjectionD11Device4_right rIL_upper3101ProjectionD11Device4_right 364 26 50 2245566 88806313 = (2257410, 90148144) := by decide +kernel
private theorem upper3101ProjectionD11Device4_right_6 : pluckerChunk 130 38 38 13 168 10 19 cML_upper3101ProjectionD11Device4_right rIL_upper3101ProjectionD11Device4_right 364 26 24 2257410 90148144 = (2257410, 90148144) := by decide +kernel
private theorem upper3101ProjectionD11Device4_right_7 : pluckerChunk 130 38 38 13 168 10 19 cML_upper3101ProjectionD11Device4_right rIL_upper3101ProjectionD11Device4_right 364 24 0 2257410 90148144 = (2257410, 90148144) := by decide +kernel
private theorem upper3101ProjectionD11Device4_right : pluckerUGFast 130 38 38 13 168 10 = (2257410, 90148144) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device4_right root_upper3101ProjectionD11Device4_right cm_upper3101ProjectionD11Device4_right rl_upper3101ProjectionD11Device4_right
  rw [show 38 + 168 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device4_right_0]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device4_right_1]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device4_right_2]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device4_right_3]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device4_right_4]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device4_right_5]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device4_right_6]
  exact upper3101ProjectionD11Device4_right_7
private def cML_upper3101ProjectionD11Device4_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 273, 286, 298, 309, 319, 328, 336, 343, 349, 354, 358, 361, 363]
private def rIL_upper3101ProjectionD11Device4_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352]
private theorem cMF_upper3101ProjectionD11Device4_left : cFastB 38 38 13 168 38 38 = 364 := by decide +kernel
private theorem root_upper3101ProjectionD11Device4_left : Nat.sqrt 364 = 19 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device4_left : buildCMid 38 38 13 168 (nmin (130 + 1) 38) 0 = cML_upper3101ProjectionD11Device4_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device4_left : buildRInf 13 364 200 1 = rIL_upper3101ProjectionD11Device4_left := by decide +kernel
private theorem upper3101ProjectionD11Device4_left_0 : pluckerChunk 130 38 38 13 168 13 19 cML_upper3101ProjectionD11Device4_left rIL_upper3101ProjectionD11Device4_left 364 26 180 0 0 = (183050, 2899560) := by decide +kernel
private theorem upper3101ProjectionD11Device4_left_1 : pluckerChunk 130 38 38 13 168 13 19 cML_upper3101ProjectionD11Device4_left rIL_upper3101ProjectionD11Device4_left 364 26 154 183050 2899560 = (945047, 19683123) := by decide +kernel
private theorem upper3101ProjectionD11Device4_left_2 : pluckerChunk 130 38 38 13 168 13 19 cML_upper3101ProjectionD11Device4_left rIL_upper3101ProjectionD11Device4_left 364 26 128 945047 19683123 = (1579473, 47871985) := by decide +kernel
private theorem upper3101ProjectionD11Device4_left_3 : pluckerChunk 130 38 38 13 168 13 19 cML_upper3101ProjectionD11Device4_left rIL_upper3101ProjectionD11Device4_left 364 26 102 1579473 47871985 = (1967835, 75094167) := by decide +kernel
private theorem upper3101ProjectionD11Device4_left_4 : pluckerChunk 130 38 38 13 168 13 19 cML_upper3101ProjectionD11Device4_left rIL_upper3101ProjectionD11Device4_left 364 26 76 1967835 75094167 = (2111918, 88734056) := by decide +kernel
private theorem upper3101ProjectionD11Device4_left_5 : pluckerChunk 130 38 38 13 168 13 19 cML_upper3101ProjectionD11Device4_left rIL_upper3101ProjectionD11Device4_left 364 26 50 2111918 88734056 = (2116503, 89271115) := by decide +kernel
private theorem upper3101ProjectionD11Device4_left_6 : pluckerChunk 130 38 38 13 168 13 19 cML_upper3101ProjectionD11Device4_left rIL_upper3101ProjectionD11Device4_left 364 26 24 2116503 89271115 = (2116503, 89271115) := by decide +kernel
private theorem upper3101ProjectionD11Device4_left_7 : pluckerChunk 130 38 38 13 168 13 19 cML_upper3101ProjectionD11Device4_left rIL_upper3101ProjectionD11Device4_left 364 24 0 2116503 89271115 = (2116503, 89271115) := by decide +kernel
private theorem upper3101ProjectionD11Device4_left : pluckerUGFast 130 38 38 13 168 13 = (2116503, 89271115) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device4_left root_upper3101ProjectionD11Device4_left cm_upper3101ProjectionD11Device4_left rl_upper3101ProjectionD11Device4_left
  rw [show 38 + 168 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device4_left_0]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device4_left_1]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device4_left_2]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device4_left_3]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device4_left_4]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device4_left_5]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device4_left_6]
  exact upper3101ProjectionD11Device4_left_7
theorem upper3101ProjectionD11Device4_ok : proved 3101 3200 upper3101ProjectionD11Device4 := by
  change skewCheck 3101 3200 8500000 13 ⟨95,130,38,38,13,10,119⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device4_count upper3101ProjectionD11Device4_rank upper3101ProjectionD11Device4_left upper3101ProjectionD11Device4_right (by decide +kernel)

def upper3101ProjectionD11Device5 : Device := ⟨⟨79,108,31,31,11,8,124⟩, 8500000, 11⟩
private theorem upper3101ProjectionD11Device5_count : triStatsFast 108 31 31 11 = (23562, 1448832, 455818) := by decide +kernel
private theorem upper3101ProjectionD11Device5_rank_0 : triRankChunk 79 31 31 11 70 39 0 = 235415 := by decide +kernel
private theorem upper3101ProjectionD11Device5_rank_1 : triRankChunk 79 31 31 11 39 0 235415 = 550961 := by decide +kernel
private theorem upper3101ProjectionD11Device5_rank : triRankFastB 79 108 31 31 11 = 550961 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device5_rank_0]
  exact upper3101ProjectionD11Device5_rank_1
private def cML_upper3101ProjectionD11Device5_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_upper3101ProjectionD11Device5_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234]
private theorem cMF_upper3101ProjectionD11Device5_right : cFastB 31 31 11 139 31 31 = 252 := by decide +kernel
private theorem root_upper3101ProjectionD11Device5_right : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device5_right : buildCMid 31 31 11 139 (nmin (108 + 1) 31) 0 = cML_upper3101ProjectionD11Device5_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device5_right : buildRInf 8 252 200 1 = rIL_upper3101ProjectionD11Device5_right := by decide +kernel
private theorem upper3101ProjectionD11Device5_right_0 : pluckerChunk 108 31 31 11 139 8 15 cML_upper3101ProjectionD11Device5_right rIL_upper3101ProjectionD11Device5_right 252 26 144 0 0 = (153381, 1665103) := by decide +kernel
private theorem upper3101ProjectionD11Device5_right_1 : pluckerChunk 108 31 31 11 139 8 15 cML_upper3101ProjectionD11Device5_right rIL_upper3101ProjectionD11Device5_right 252 26 118 153381 1665103 = (620800, 10987790) := by decide +kernel
private theorem upper3101ProjectionD11Device5_right_2 : pluckerChunk 108 31 31 11 139 8 15 cML_upper3101ProjectionD11Device5_right rIL_upper3101ProjectionD11Device5_right 252 26 92 620800 10987790 = (935842, 25000802) := by decide +kernel
private theorem upper3101ProjectionD11Device5_right_3 : pluckerChunk 108 31 31 11 139 8 15 cML_upper3101ProjectionD11Device5_right rIL_upper3101ProjectionD11Device5_right 252 26 66 935842 25000802 = (1080548, 35040118) := by decide +kernel
private theorem upper3101ProjectionD11Device5_right_4 : pluckerChunk 108 31 31 11 139 8 15 cML_upper3101ProjectionD11Device5_right rIL_upper3101ProjectionD11Device5_right 252 26 40 1080548 35040118 = (1094185, 36275431) := by decide +kernel
private theorem upper3101ProjectionD11Device5_right_5 : pluckerChunk 108 31 31 11 139 8 15 cML_upper3101ProjectionD11Device5_right rIL_upper3101ProjectionD11Device5_right 252 26 14 1094185 36275431 = (1094185, 36275431) := by decide +kernel
private theorem upper3101ProjectionD11Device5_right_6 : pluckerChunk 108 31 31 11 139 8 15 cML_upper3101ProjectionD11Device5_right rIL_upper3101ProjectionD11Device5_right 252 14 0 1094185 36275431 = (1094185, 36275431) := by decide +kernel
private theorem upper3101ProjectionD11Device5_right : pluckerUGFast 108 31 31 11 139 8 = (1094185, 36275431) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device5_right root_upper3101ProjectionD11Device5_right cm_upper3101ProjectionD11Device5_right rl_upper3101ProjectionD11Device5_right
  rw [show 31 + 139 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device5_right_0]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device5_right_1]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device5_right_2]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device5_right_3]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device5_right_4]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device5_right_5]
  exact upper3101ProjectionD11Device5_right_6
private def cML_upper3101ProjectionD11Device5_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_upper3101ProjectionD11Device5_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem cMF_upper3101ProjectionD11Device5_left : cFastB 31 31 11 139 31 31 = 252 := by decide +kernel
private theorem root_upper3101ProjectionD11Device5_left : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device5_left : buildCMid 31 31 11 139 (nmin (108 + 1) 31) 0 = cML_upper3101ProjectionD11Device5_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device5_left : buildRInf 11 252 200 1 = rIL_upper3101ProjectionD11Device5_left := by decide +kernel
private theorem upper3101ProjectionD11Device5_left_0 : pluckerChunk 108 31 31 11 139 11 15 cML_upper3101ProjectionD11Device5_left rIL_upper3101ProjectionD11Device5_left 252 26 144 0 0 = (148203, 2053663) := by decide +kernel
private theorem upper3101ProjectionD11Device5_left_1 : pluckerChunk 108 31 31 11 139 11 15 cML_upper3101ProjectionD11Device5_left rIL_upper3101ProjectionD11Device5_left 252 26 118 148203 2053663 = (593919, 12442182) := by decide +kernel
private theorem upper3101ProjectionD11Device5_left_2 : pluckerChunk 108 31 31 11 139 11 15 cML_upper3101ProjectionD11Device5_left rIL_upper3101ProjectionD11Device5_left 252 26 92 593919 12442182 = (885301, 26448070) := by decide +kernel
private theorem upper3101ProjectionD11Device5_left_3 : pluckerChunk 108 31 31 11 139 11 15 cML_upper3101ProjectionD11Device5_left rIL_upper3101ProjectionD11Device5_left 252 26 66 885301 26448070 = (1006481, 35260635) := by decide +kernel
private theorem upper3101ProjectionD11Device5_left_4 : pluckerChunk 108 31 31 11 139 11 15 cML_upper3101ProjectionD11Device5_left rIL_upper3101ProjectionD11Device5_left 252 26 40 1006481 35260635 = (1012754, 35850298) := by decide +kernel
private theorem upper3101ProjectionD11Device5_left_5 : pluckerChunk 108 31 31 11 139 11 15 cML_upper3101ProjectionD11Device5_left rIL_upper3101ProjectionD11Device5_left 252 26 14 1012754 35850298 = (1012754, 35850298) := by decide +kernel
private theorem upper3101ProjectionD11Device5_left_6 : pluckerChunk 108 31 31 11 139 11 15 cML_upper3101ProjectionD11Device5_left rIL_upper3101ProjectionD11Device5_left 252 14 0 1012754 35850298 = (1012754, 35850298) := by decide +kernel
private theorem upper3101ProjectionD11Device5_left : pluckerUGFast 108 31 31 11 139 11 = (1012754, 35850298) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device5_left root_upper3101ProjectionD11Device5_left cm_upper3101ProjectionD11Device5_left rl_upper3101ProjectionD11Device5_left
  rw [show 31 + 139 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device5_left_0]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device5_left_1]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device5_left_2]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device5_left_3]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device5_left_4]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device5_left_5]
  exact upper3101ProjectionD11Device5_left_6
theorem upper3101ProjectionD11Device5_ok : proved 3101 3200 upper3101ProjectionD11Device5 := by
  change skewCheck 3101 3200 8500000 11 ⟨79,108,31,31,11,8,124⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device5_count upper3101ProjectionD11Device5_rank upper3101ProjectionD11Device5_left upper3101ProjectionD11Device5_right (by decide +kernel)

def upper3101ProjectionD11Device6 : Device := ⟨⟨67,92,26,26,9,4,99⟩, 8500000, 9⟩
private theorem upper3101ProjectionD11Device6_count : triStatsFast 92 26 26 9 = (14400, 752835, 232470) := by decide +kernel
private theorem upper3101ProjectionD11Device6_rank_0 : triRankChunk 67 26 26 9 70 23 0 = 192570 := by decide +kernel
private theorem upper3101ProjectionD11Device6_rank_1 : triRankChunk 67 26 26 9 23 0 192570 = 285270 := by decide +kernel
private theorem upper3101ProjectionD11Device6_rank : triRankFastB 67 92 26 26 9 = 285270 := by
  apply triRankFastB_of_chunk
  rw [show 92 + 1 = 70 + 23 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device6_rank_0]
  exact upper3101ProjectionD11Device6_rank_1
private def cML_upper3101ProjectionD11Device6_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_upper3101ProjectionD11Device6_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_upper3101ProjectionD11Device6_right : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem root_upper3101ProjectionD11Device6_right : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device6_right : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_upper3101ProjectionD11Device6_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device6_right : buildRInf 4 180 200 1 = rIL_upper3101ProjectionD11Device6_right := by decide +kernel
private theorem upper3101ProjectionD11Device6_right_0 : pluckerChunk 92 26 26 9 118 4 13 cML_upper3101ProjectionD11Device6_right rIL_upper3101ProjectionD11Device6_right 180 26 118 0 0 = (130200, 905780) := by decide +kernel
private theorem upper3101ProjectionD11Device6_right_1 : pluckerChunk 92 26 26 9 118 4 13 cML_upper3101ProjectionD11Device6_right rIL_upper3101ProjectionD11Device6_right 180 26 92 130200 905780 = (415452, 6134799) := by decide +kernel
private theorem upper3101ProjectionD11Device6_right_2 : pluckerChunk 92 26 26 9 118 4 13 cML_upper3101ProjectionD11Device6_right rIL_upper3101ProjectionD11Device6_right 180 26 66 415452 6134799 = (580682, 13278169) := by decide +kernel
private theorem upper3101ProjectionD11Device6_right_3 : pluckerChunk 92 26 26 9 118 4 13 cML_upper3101ProjectionD11Device6_right rIL_upper3101ProjectionD11Device6_right 180 26 40 580682 13278169 = (627613, 16384122) := by decide +kernel
private theorem upper3101ProjectionD11Device6_right_4 : pluckerChunk 92 26 26 9 118 4 13 cML_upper3101ProjectionD11Device6_right rIL_upper3101ProjectionD11Device6_right 180 26 14 627613 16384122 = (627752, 16396301) := by decide +kernel
private theorem upper3101ProjectionD11Device6_right_5 : pluckerChunk 92 26 26 9 118 4 13 cML_upper3101ProjectionD11Device6_right rIL_upper3101ProjectionD11Device6_right 180 14 0 627752 16396301 = (627752, 16396301) := by decide +kernel
private theorem upper3101ProjectionD11Device6_right : pluckerUGFast 92 26 26 9 118 4 = (627752, 16396301) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device6_right root_upper3101ProjectionD11Device6_right cm_upper3101ProjectionD11Device6_right rl_upper3101ProjectionD11Device6_right
  rw [show 26 + 118 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device6_right_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device6_right_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device6_right_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device6_right_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device6_right_4]
  exact upper3101ProjectionD11Device6_right_5
private def cML_upper3101ProjectionD11Device6_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_upper3101ProjectionD11Device6_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171]
private theorem cMF_upper3101ProjectionD11Device6_left : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem root_upper3101ProjectionD11Device6_left : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device6_left : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_upper3101ProjectionD11Device6_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device6_left : buildRInf 9 180 200 1 = rIL_upper3101ProjectionD11Device6_left := by decide +kernel
private theorem upper3101ProjectionD11Device6_left_0 : pluckerChunk 92 26 26 9 118 9 13 cML_upper3101ProjectionD11Device6_left rIL_upper3101ProjectionD11Device6_left 180 26 118 0 0 = (121725, 1455755) := by decide +kernel
private theorem upper3101ProjectionD11Device6_left_1 : pluckerChunk 92 26 26 9 118 9 13 cML_upper3101ProjectionD11Device6_left rIL_upper3101ProjectionD11Device6_left 180 26 92 121725 1455755 = (376998, 7738980) := by decide +kernel
private theorem upper3101ProjectionD11Device6_left_2 : pluckerChunk 92 26 26 9 118 9 13 cML_upper3101ProjectionD11Device6_left rIL_upper3101ProjectionD11Device6_left 180 26 66 376998 7738980 = (510690, 14397918) := by decide +kernel
private theorem upper3101ProjectionD11Device6_left_3 : pluckerChunk 92 26 26 9 118 9 13 cML_upper3101ProjectionD11Device6_left rIL_upper3101ProjectionD11Device6_left 180 26 40 510690 14397918 = (533868, 16051702) := by decide +kernel
private theorem upper3101ProjectionD11Device6_left_4 : pluckerChunk 92 26 26 9 118 9 13 cML_upper3101ProjectionD11Device6_left rIL_upper3101ProjectionD11Device6_left 180 26 14 533868 16051702 = (533868, 16051702) := by decide +kernel
private theorem upper3101ProjectionD11Device6_left_5 : pluckerChunk 92 26 26 9 118 9 13 cML_upper3101ProjectionD11Device6_left rIL_upper3101ProjectionD11Device6_left 180 14 0 533868 16051702 = (533868, 16051702) := by decide +kernel
private theorem upper3101ProjectionD11Device6_left : pluckerUGFast 92 26 26 9 118 9 = (533868, 16051702) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device6_left root_upper3101ProjectionD11Device6_left cm_upper3101ProjectionD11Device6_left rl_upper3101ProjectionD11Device6_left
  rw [show 26 + 118 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device6_left_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device6_left_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device6_left_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device6_left_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device6_left_4]
  exact upper3101ProjectionD11Device6_left_5
theorem upper3101ProjectionD11Device6_ok : proved 3101 3200 upper3101ProjectionD11Device6 := by
  change skewCheck 3101 3200 8500000 9 ⟨67,92,26,26,9,4,99⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device6_count upper3101ProjectionD11Device6_rank upper3101ProjectionD11Device6_left upper3101ProjectionD11Device6_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper3101ProjectionD11Device7 : Device := ⟨⟨57,78,22,22,8,3,109⟩, 8500000, 8⟩
private theorem upper3101ProjectionD11Device7_count : triStatsFast 78 22 22 8 = (9180, 406800, 126120) := by decide +kernel
private theorem upper3101ProjectionD11Device7_rank_0 : triRankChunk 57 22 22 8 70 9 0 = 147330 := by decide +kernel
private theorem upper3101ProjectionD11Device7_rank_1 : triRankChunk 57 22 22 8 9 0 147330 = 155745 := by decide +kernel
private theorem upper3101ProjectionD11Device7_rank : triRankFastB 57 78 22 22 8 = 155745 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device7_rank_0]
  exact upper3101ProjectionD11Device7_rank_1
private def cML_upper3101ProjectionD11Device7_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_upper3101ProjectionD11Device7_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126]
private theorem cMF_upper3101ProjectionD11Device7_right : cFastB 22 22 8 100 22 22 = 135 := by decide +kernel
private theorem root_upper3101ProjectionD11Device7_right : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device7_right : buildCMid 22 22 8 100 (nmin (78 + 1) 22) 0 = cML_upper3101ProjectionD11Device7_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device7_right : buildRInf 3 135 200 1 = rIL_upper3101ProjectionD11Device7_right := by decide +kernel
private theorem upper3101ProjectionD11Device7_right_0 : pluckerChunk 78 22 22 8 100 3 11 cML_upper3101ProjectionD11Device7_right rIL_upper3101ProjectionD11Device7_right 135 26 96 0 0 = (102578, 639573) := by decide +kernel
private theorem upper3101ProjectionD11Device7_right_1 : pluckerChunk 78 22 22 8 100 3 11 cML_upper3101ProjectionD11Device7_right rIL_upper3101ProjectionD11Device7_right 135 26 70 102578 639573 = (266963, 3938729) := by decide +kernel
private theorem upper3101ProjectionD11Device7_right_2 : pluckerChunk 78 22 22 8 100 3 11 cML_upper3101ProjectionD11Device7_right rIL_upper3101ProjectionD11Device7_right 135 26 44 266963 3938729 = (340457, 7208068) := by decide +kernel
private theorem upper3101ProjectionD11Device7_right_3 : pluckerChunk 78 22 22 8 100 3 11 cML_upper3101ProjectionD11Device7_right rIL_upper3101ProjectionD11Device7_right 135 26 18 340457 7208068 = (346078, 7570185) := by decide +kernel
private theorem upper3101ProjectionD11Device7_right_4 : pluckerChunk 78 22 22 8 100 3 11 cML_upper3101ProjectionD11Device7_right rIL_upper3101ProjectionD11Device7_right 135 18 0 346078 7570185 = (346078, 7570185) := by decide +kernel
private theorem upper3101ProjectionD11Device7_right : pluckerUGFast 78 22 22 8 100 3 = (346078, 7570185) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device7_right root_upper3101ProjectionD11Device7_right cm_upper3101ProjectionD11Device7_right rl_upper3101ProjectionD11Device7_right
  rw [show 22 + 100 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device7_right_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device7_right_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device7_right_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device7_right_3]
  exact upper3101ProjectionD11Device7_right_4
private def cML_upper3101ProjectionD11Device7_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_upper3101ProjectionD11Device7_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132]
private theorem cMF_upper3101ProjectionD11Device7_left : cFastB 22 22 8 100 22 22 = 135 := by decide +kernel
private theorem root_upper3101ProjectionD11Device7_left : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device7_left : buildCMid 22 22 8 100 (nmin (78 + 1) 22) 0 = cML_upper3101ProjectionD11Device7_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device7_left : buildRInf 8 135 200 1 = rIL_upper3101ProjectionD11Device7_left := by decide +kernel
private theorem upper3101ProjectionD11Device7_left_0 : pluckerChunk 78 22 22 8 100 8 11 cML_upper3101ProjectionD11Device7_left rIL_upper3101ProjectionD11Device7_left 135 26 96 0 0 = (94329, 1071935) := by decide +kernel
private theorem upper3101ProjectionD11Device7_left_1 : pluckerChunk 78 22 22 8 100 8 11 cML_upper3101ProjectionD11Device7_left rIL_upper3101ProjectionD11Device7_left 135 26 70 94329 1071935 = (235105, 4825272) := by decide +kernel
private theorem upper3101ProjectionD11Device7_left_2 : pluckerChunk 78 22 22 8 100 8 11 cML_upper3101ProjectionD11Device7_left rIL_upper3101ProjectionD11Device7_left 135 26 44 235105 4825272 = (284878, 7336351) := by decide +kernel
private theorem upper3101ProjectionD11Device7_left_3 : pluckerChunk 78 22 22 8 100 8 11 cML_upper3101ProjectionD11Device7_left rIL_upper3101ProjectionD11Device7_left 135 26 18 284878 7336351 = (285455, 7377372) := by decide +kernel
private theorem upper3101ProjectionD11Device7_left_4 : pluckerChunk 78 22 22 8 100 8 11 cML_upper3101ProjectionD11Device7_left rIL_upper3101ProjectionD11Device7_left 135 18 0 285455 7377372 = (285455, 7377372) := by decide +kernel
private theorem upper3101ProjectionD11Device7_left : pluckerUGFast 78 22 22 8 100 8 = (285455, 7377372) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device7_left root_upper3101ProjectionD11Device7_left cm_upper3101ProjectionD11Device7_left rl_upper3101ProjectionD11Device7_left
  rw [show 22 + 100 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device7_left_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device7_left_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device7_left_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device7_left_3]
  exact upper3101ProjectionD11Device7_left_4
theorem upper3101ProjectionD11Device7_ok : proved 3101 3200 upper3101ProjectionD11Device7 := by
  change skewCheck 3101 3200 8500000 8 ⟨57,78,22,22,8,3,109⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device7_count upper3101ProjectionD11Device7_rank upper3101ProjectionD11Device7_left upper3101ProjectionD11Device7_right (by decide +kernel)

def upper3101ProjectionD11Device8 : Device := ⟨⟨89,122,35,35,12,15,194⟩, 8500000, 12⟩
private theorem upper3101ProjectionD11Device8_count : triStatsFast 122 35 35 12 = (32916, 2286232, 715806) := by decide +kernel
private theorem upper3101ProjectionD11Device8_rank_0 : triRankChunk 89 35 35 12 70 53 0 = 252797 := by decide +kernel
private theorem upper3101ProjectionD11Device8_rank_1 : triRankChunk 89 35 35 12 53 0 252797 = 863329 := by decide +kernel
private theorem upper3101ProjectionD11Device8_rank : triRankFastB 89 122 35 35 12 = 863329 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device8_rank_0]
  exact upper3101ProjectionD11Device8_rank_1
private def cML_upper3101ProjectionD11Device8_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_upper3101ProjectionD11Device8_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290]
private theorem cMF_upper3101ProjectionD11Device8_right : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_upper3101ProjectionD11Device8_right : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device8_right : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_upper3101ProjectionD11Device8_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device8_right : buildRInf 15 312 200 1 = rIL_upper3101ProjectionD11Device8_right := by decide +kernel
private theorem upper3101ProjectionD11Device8_right_0 : pluckerChunk 122 35 35 12 157 15 17 cML_upper3101ProjectionD11Device8_right rIL_upper3101ProjectionD11Device8_right 312 26 166 0 0 = (165760, 2957660) := by decide +kernel
private theorem upper3101ProjectionD11Device8_right_1 : pluckerChunk 122 35 35 12 157 15 17 cML_upper3101ProjectionD11Device8_right rIL_upper3101ProjectionD11Device8_right 312 26 140 165760 2957660 = (771471, 18376450) := by decide +kernel
private theorem upper3101ProjectionD11Device8_right_2 : pluckerChunk 122 35 35 12 157 15 17 cML_upper3101ProjectionD11Device8_right rIL_upper3101ProjectionD11Device8_right 312 26 114 771471 18376450 = (1222961, 40576524) := by decide +kernel
private theorem upper3101ProjectionD11Device8_right_3 : pluckerChunk 122 35 35 12 157 15 17 cML_upper3101ProjectionD11Device8_right rIL_upper3101ProjectionD11Device8_right 312 26 88 1222961 40576524 = (1463539, 58519150) := by decide +kernel
private theorem upper3101ProjectionD11Device8_right_4 : pluckerChunk 122 35 35 12 157 15 17 cML_upper3101ProjectionD11Device8_right rIL_upper3101ProjectionD11Device8_right 312 26 62 1463539 58519150 = (1510531, 63085695) := by decide +kernel
private theorem upper3101ProjectionD11Device8_right_5 : pluckerChunk 122 35 35 12 157 15 17 cML_upper3101ProjectionD11Device8_right rIL_upper3101ProjectionD11Device8_right 312 26 36 1510531 63085695 = (1510531, 63085695) := by decide +kernel
private theorem upper3101ProjectionD11Device8_right_6 : pluckerChunk 122 35 35 12 157 15 17 cML_upper3101ProjectionD11Device8_right rIL_upper3101ProjectionD11Device8_right 312 26 10 1510531 63085695 = (1510531, 63085695) := by decide +kernel
private theorem upper3101ProjectionD11Device8_right_7 : pluckerChunk 122 35 35 12 157 15 17 cML_upper3101ProjectionD11Device8_right rIL_upper3101ProjectionD11Device8_right 312 10 0 1510531 63085695 = (1510531, 63085695) := by decide +kernel
private theorem upper3101ProjectionD11Device8_right : pluckerUGFast 122 35 35 12 157 15 = (1510531, 63085695) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device8_right root_upper3101ProjectionD11Device8_right cm_upper3101ProjectionD11Device8_right rl_upper3101ProjectionD11Device8_right
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device8_right_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device8_right_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device8_right_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device8_right_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device8_right_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device8_right_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device8_right_6]
  exact upper3101ProjectionD11Device8_right_7
private def cML_upper3101ProjectionD11Device8_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_upper3101ProjectionD11Device8_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem cMF_upper3101ProjectionD11Device8_left : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_upper3101ProjectionD11Device8_left : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device8_left : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_upper3101ProjectionD11Device8_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device8_left : buildRInf 12 312 200 1 = rIL_upper3101ProjectionD11Device8_left := by decide +kernel
private theorem upper3101ProjectionD11Device8_left_0 : pluckerChunk 122 35 35 12 157 12 17 cML_upper3101ProjectionD11Device8_left rIL_upper3101ProjectionD11Device8_left 312 26 166 0 0 = (170947, 2537219) := by decide +kernel
private theorem upper3101ProjectionD11Device8_left_1 : pluckerChunk 122 35 35 12 157 12 17 cML_upper3101ProjectionD11Device8_left rIL_upper3101ProjectionD11Device8_left 312 26 140 170947 2537219 = (800363, 16587923) := by decide +kernel
private theorem upper3101ProjectionD11Device8_left_2 : pluckerChunk 122 35 35 12 157 12 17 cML_upper3101ProjectionD11Device8_left rIL_upper3101ProjectionD11Device8_left 312 26 114 800363 16587923 = (1278295, 38538033) := by decide +kernel
private theorem upper3101ProjectionD11Device8_left_3 : pluckerChunk 122 35 35 12 157 12 17 cML_upper3101ProjectionD11Device8_left rIL_upper3101ProjectionD11Device8_left 312 26 88 1278295 38538033 = (1545315, 57605679) := by decide +kernel
private theorem upper3101ProjectionD11Device8_left_4 : pluckerChunk 122 35 35 12 157 12 17 cML_upper3101ProjectionD11Device8_left rIL_upper3101ProjectionD11Device8_left 312 26 62 1545315 57605679 = (1611297, 63847003) := by decide +kernel
private theorem upper3101ProjectionD11Device8_left_5 : pluckerChunk 122 35 35 12 157 12 17 cML_upper3101ProjectionD11Device8_left rIL_upper3101ProjectionD11Device8_left 312 26 36 1611297 63847003 = (1611314, 63849041) := by decide +kernel
private theorem upper3101ProjectionD11Device8_left_6 : pluckerChunk 122 35 35 12 157 12 17 cML_upper3101ProjectionD11Device8_left rIL_upper3101ProjectionD11Device8_left 312 26 10 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem upper3101ProjectionD11Device8_left_7 : pluckerChunk 122 35 35 12 157 12 17 cML_upper3101ProjectionD11Device8_left rIL_upper3101ProjectionD11Device8_left 312 10 0 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem upper3101ProjectionD11Device8_left : pluckerUGFast 122 35 35 12 157 12 = (1611314, 63849041) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device8_left root_upper3101ProjectionD11Device8_left cm_upper3101ProjectionD11Device8_left rl_upper3101ProjectionD11Device8_left
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device8_left_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device8_left_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device8_left_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device8_left_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device8_left_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device8_left_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device8_left_6]
  exact upper3101ProjectionD11Device8_left_7
theorem upper3101ProjectionD11Device8_ok : proved 3101 3200 upper3101ProjectionD11Device8 := by
  change skewCheck 3101 3200 8500000 12 ⟨89,122,35,35,12,15,194⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device8_count upper3101ProjectionD11Device8_rank upper3101ProjectionD11Device8_left upper3101ProjectionD11Device8_right (by decide +kernel)

def upper3101ProjectionD11Device9 : Device := ⟨⟨81,111,32,32,11,10,145⟩, 8500000, 11⟩
private theorem upper3101ProjectionD11Device9_count : triStatsFast 111 32 32 11 = (25344, 1602458, 503668) := by decide +kernel
private theorem upper3101ProjectionD11Device9_rank_0 : triRankChunk 81 32 32 11 70 42 0 = 238039 := by decide +kernel
private theorem upper3101ProjectionD11Device9_rank_1 : triRankChunk 81 32 32 11 42 0 238039 = 605285 := by decide +kernel
private theorem upper3101ProjectionD11Device9_rank : triRankFastB 81 111 32 32 11 = 605285 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device9_rank_0]
  exact upper3101ProjectionD11Device9_rank_1
private def cML_upper3101ProjectionD11Device9_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_upper3101ProjectionD11Device9_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255]
private theorem cMF_upper3101ProjectionD11Device9_right : cFastB 32 32 11 143 32 32 = 264 := by decide +kernel
private theorem root_upper3101ProjectionD11Device9_right : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device9_right : buildCMid 32 32 11 143 (nmin (111 + 1) 32) 0 = cML_upper3101ProjectionD11Device9_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device9_right : buildRInf 10 264 200 1 = rIL_upper3101ProjectionD11Device9_right := by decide +kernel
private theorem upper3101ProjectionD11Device9_right_0 : pluckerChunk 111 32 32 11 143 10 16 cML_upper3101ProjectionD11Device9_right rIL_upper3101ProjectionD11Device9_right 264 26 149 0 0 = (155107, 1994000) := by decide +kernel
private theorem upper3101ProjectionD11Device9_right_1 : pluckerChunk 111 32 32 11 143 10 16 cML_upper3101ProjectionD11Device9_right rIL_upper3101ProjectionD11Device9_right 264 26 123 155107 1994000 = (645783, 12651678) := by decide +kernel
private theorem upper3101ProjectionD11Device9_right_2 : pluckerChunk 111 32 32 11 143 10 16 cML_upper3101ProjectionD11Device9_right rIL_upper3101ProjectionD11Device9_right 264 26 97 645783 12651678 = (981859, 28169778) := by decide +kernel
private theorem upper3101ProjectionD11Device9_right_3 : pluckerChunk 111 32 32 11 143 10 16 cML_upper3101ProjectionD11Device9_right rIL_upper3101ProjectionD11Device9_right 264 26 71 981859 28169778 = (1139476, 39391526) := by decide +kernel
private theorem upper3101ProjectionD11Device9_right_4 : pluckerChunk 111 32 32 11 143 10 16 cML_upper3101ProjectionD11Device9_right rIL_upper3101ProjectionD11Device9_right 264 26 45 1139476 39391526 = (1155703, 40895186) := by decide +kernel
private theorem upper3101ProjectionD11Device9_right_5 : pluckerChunk 111 32 32 11 143 10 16 cML_upper3101ProjectionD11Device9_right rIL_upper3101ProjectionD11Device9_right 264 26 19 1155703 40895186 = (1155703, 40895186) := by decide +kernel
private theorem upper3101ProjectionD11Device9_right_6 : pluckerChunk 111 32 32 11 143 10 16 cML_upper3101ProjectionD11Device9_right rIL_upper3101ProjectionD11Device9_right 264 19 0 1155703 40895186 = (1155703, 40895186) := by decide +kernel
private theorem upper3101ProjectionD11Device9_right : pluckerUGFast 111 32 32 11 143 10 = (1155703, 40895186) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device9_right root_upper3101ProjectionD11Device9_right cm_upper3101ProjectionD11Device9_right rl_upper3101ProjectionD11Device9_right
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device9_right_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device9_right_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device9_right_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device9_right_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device9_right_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device9_right_5]
  exact upper3101ProjectionD11Device9_right_6
private def cML_upper3101ProjectionD11Device9_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_upper3101ProjectionD11Device9_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem cMF_upper3101ProjectionD11Device9_left : cFastB 32 32 11 143 32 32 = 264 := by decide +kernel
private theorem root_upper3101ProjectionD11Device9_left : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device9_left : buildCMid 32 32 11 143 (nmin (111 + 1) 32) 0 = cML_upper3101ProjectionD11Device9_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device9_left : buildRInf 11 264 200 1 = rIL_upper3101ProjectionD11Device9_left := by decide +kernel
private theorem upper3101ProjectionD11Device9_left_0 : pluckerChunk 111 32 32 11 143 11 16 cML_upper3101ProjectionD11Device9_left rIL_upper3101ProjectionD11Device9_left 264 26 149 0 0 = (153381, 2125246) := by decide +kernel
private theorem upper3101ProjectionD11Device9_left_1 : pluckerChunk 111 32 32 11 143 11 16 cML_upper3101ProjectionD11Device9_left rIL_upper3101ProjectionD11Device9_left 264 26 123 153381 2125246 = (636729, 13153888) := by decide +kernel
private theorem upper3101ProjectionD11Device9_left_2 : pluckerChunk 111 32 32 11 143 11 16 cML_upper3101ProjectionD11Device9_left rIL_upper3101ProjectionD11Device9_left 264 26 97 636729 13153888 = (964771, 28683402) := by decide +kernel
private theorem upper3101ProjectionD11Device9_left_3 : pluckerChunk 111 32 32 11 143 11 16 cML_upper3101ProjectionD11Device9_left rIL_upper3101ProjectionD11Device9_left 264 26 71 964771 28683402 = (1114365, 39499632) := by decide +kernel
private theorem upper3101ProjectionD11Device9_left_4 : pluckerChunk 111 32 32 11 143 11 16 cML_upper3101ProjectionD11Device9_left rIL_upper3101ProjectionD11Device9_left 264 26 45 1114365 39499632 = (1127483, 40729140) := by decide +kernel
private theorem upper3101ProjectionD11Device9_left_5 : pluckerChunk 111 32 32 11 143 11 16 cML_upper3101ProjectionD11Device9_left rIL_upper3101ProjectionD11Device9_left 264 26 19 1127483 40729140 = (1127483, 40729140) := by decide +kernel
private theorem upper3101ProjectionD11Device9_left_6 : pluckerChunk 111 32 32 11 143 11 16 cML_upper3101ProjectionD11Device9_left rIL_upper3101ProjectionD11Device9_left 264 19 0 1127483 40729140 = (1127483, 40729140) := by decide +kernel
private theorem upper3101ProjectionD11Device9_left : pluckerUGFast 111 32 32 11 143 11 = (1127483, 40729140) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device9_left root_upper3101ProjectionD11Device9_left cm_upper3101ProjectionD11Device9_left rl_upper3101ProjectionD11Device9_left
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device9_left_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device9_left_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device9_left_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device9_left_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device9_left_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device9_left_5]
  exact upper3101ProjectionD11Device9_left_6
theorem upper3101ProjectionD11Device9_ok : proved 3101 3200 upper3101ProjectionD11Device9 := by
  change skewCheck 3101 3200 8500000 11 ⟨81,111,32,32,11,10,145⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device9_count upper3101ProjectionD11Device9_rank upper3101ProjectionD11Device9_left upper3101ProjectionD11Device9_right (by decide +kernel)

def upper3101ProjectionD11Device10 : Device := ⟨⟨57,78,22,22,7,3,116⟩, 8500000, 7⟩
private theorem upper3101ProjectionD11Device10_count : triStatsFast 78 22 22 7 = (8704, 385632, 117104) := by decide +kernel
private theorem upper3101ProjectionD11Device10_rank_0 : triRankChunk 57 22 22 7 70 9 0 = 139490 := by decide +kernel
private theorem upper3101ProjectionD11Device10_rank_1 : triRankChunk 57 22 22 7 9 0 139490 = 147856 := by decide +kernel
private theorem upper3101ProjectionD11Device10_rank : triRankFastB 57 78 22 22 7 = 147856 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device10_rank_0]
  exact upper3101ProjectionD11Device10_rank_1
private def cML_upper3101ProjectionD11Device10_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 107, 113, 118, 122, 125, 127]
private def rIL_upper3101ProjectionD11Device10_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126]
private theorem cMF_upper3101ProjectionD11Device10_right : cFastB 22 22 7 100 22 22 = 128 := by decide +kernel
private theorem root_upper3101ProjectionD11Device10_right : Nat.sqrt 128 = 11 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device10_right : buildCMid 22 22 7 100 (nmin (78 + 1) 22) 0 = cML_upper3101ProjectionD11Device10_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device10_right : buildRInf 3 128 200 1 = rIL_upper3101ProjectionD11Device10_right := by decide +kernel
private theorem upper3101ProjectionD11Device10_right_0 : pluckerChunk 78 22 22 7 100 3 11 cML_upper3101ProjectionD11Device10_right rIL_upper3101ProjectionD11Device10_right 128 26 96 0 0 = (99324, 631949) := by decide +kernel
private theorem upper3101ProjectionD11Device10_right_1 : pluckerChunk 78 22 22 7 100 3 11 cML_upper3101ProjectionD11Device10_right rIL_upper3101ProjectionD11Device10_right 128 26 70 99324 631949 = (254037, 3792437) := by decide +kernel
private theorem upper3101ProjectionD11Device10_right_2 : pluckerChunk 78 22 22 7 100 3 11 cML_upper3101ProjectionD11Device10_right rIL_upper3101ProjectionD11Device10_right 128 26 44 254037 3792437 = (322526, 6865125) := by decide +kernel
private theorem upper3101ProjectionD11Device10_right_3 : pluckerChunk 78 22 22 7 100 3 11 cML_upper3101ProjectionD11Device10_right rIL_upper3101ProjectionD11Device10_right 128 26 18 322526 6865125 = (327412, 7182137) := by decide +kernel
private theorem upper3101ProjectionD11Device10_right_4 : pluckerChunk 78 22 22 7 100 3 11 cML_upper3101ProjectionD11Device10_right rIL_upper3101ProjectionD11Device10_right 128 18 0 327412 7182137 = (327412, 7182137) := by decide +kernel
private theorem upper3101ProjectionD11Device10_right : pluckerUGFast 78 22 22 7 100 3 = (327412, 7182137) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device10_right root_upper3101ProjectionD11Device10_right cm_upper3101ProjectionD11Device10_right rl_upper3101ProjectionD11Device10_right
  rw [show 22 + 100 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device10_right_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device10_right_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device10_right_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device10_right_3]
  exact upper3101ProjectionD11Device10_right_4
private def cML_upper3101ProjectionD11Device10_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 107, 113, 118, 122, 125, 127]
private def rIL_upper3101ProjectionD11Device10_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem cMF_upper3101ProjectionD11Device10_left : cFastB 22 22 7 100 22 22 = 128 := by decide +kernel
private theorem root_upper3101ProjectionD11Device10_left : Nat.sqrt 128 = 11 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device10_left : buildCMid 22 22 7 100 (nmin (78 + 1) 22) 0 = cML_upper3101ProjectionD11Device10_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device10_left : buildRInf 7 128 200 1 = rIL_upper3101ProjectionD11Device10_left := by decide +kernel
private theorem upper3101ProjectionD11Device10_left_0 : pluckerChunk 78 22 22 7 100 7 11 cML_upper3101ProjectionD11Device10_left rIL_upper3101ProjectionD11Device10_left 128 26 96 0 0 = (92922, 972632) := by decide +kernel
private theorem upper3101ProjectionD11Device10_left_1 : pluckerChunk 78 22 22 7 100 7 11 cML_upper3101ProjectionD11Device10_left rIL_upper3101ProjectionD11Device10_left 128 26 70 92922 972632 = (229288, 4495441) := by decide +kernel
private theorem upper3101ProjectionD11Device10_left_2 : pluckerChunk 78 22 22 7 100 7 11 cML_upper3101ProjectionD11Device10_left rIL_upper3101ProjectionD11Device10_left 128 26 44 229288 4495441 = (279280, 6984742) := by decide +kernel
private theorem upper3101ProjectionD11Device10_left_3 : pluckerChunk 78 22 22 7 100 7 11 cML_upper3101ProjectionD11Device10_left rIL_upper3101ProjectionD11Device10_left 128 26 18 279280 6984742 = (280096, 7042131) := by decide +kernel
private theorem upper3101ProjectionD11Device10_left_4 : pluckerChunk 78 22 22 7 100 7 11 cML_upper3101ProjectionD11Device10_left rIL_upper3101ProjectionD11Device10_left 128 18 0 280096 7042131 = (280096, 7042131) := by decide +kernel
private theorem upper3101ProjectionD11Device10_left : pluckerUGFast 78 22 22 7 100 7 = (280096, 7042131) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device10_left root_upper3101ProjectionD11Device10_left cm_upper3101ProjectionD11Device10_left rl_upper3101ProjectionD11Device10_left
  rw [show 22 + 100 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device10_left_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device10_left_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device10_left_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device10_left_3]
  exact upper3101ProjectionD11Device10_left_4
theorem upper3101ProjectionD11Device10_ok : proved 3101 3200 upper3101ProjectionD11Device10 := by
  change skewCheck 3101 3200 8500000 7 ⟨57,78,22,22,7,3,116⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device10_count upper3101ProjectionD11Device10_rank upper3101ProjectionD11Device10_left upper3101ProjectionD11Device10_right (by decide +kernel)

def upper3101ProjectionD11Device11 : Device := ⟨⟨53,73,20,20,6,2,117⟩, 8500000, 6⟩
private theorem upper3101ProjectionD11Device11_count : triStatsFast 73 20 20 6 = (6720, 277690, 81396) := by decide +kernel
private theorem upper3101ProjectionD11Device11_rank_0 : triRankChunk 53 20 20 6 70 4 0 = 104909 := by decide +kernel
private theorem upper3101ProjectionD11Device11_rank_1 : triRankChunk 53 20 20 6 4 0 104909 = 105924 := by decide +kernel
private theorem upper3101ProjectionD11Device11_rank : triRankFastB 53 73 20 20 6 = 105924 := by
  apply triRankFastB_of_chunk
  rw [show 73 + 1 = 70 + 4 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device11_rank_0]
  exact upper3101ProjectionD11Device11_rank_1
private def cML_upper3101ProjectionD11Device11_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 90, 95, 99, 102, 104]
private def rIL_upper3101ProjectionD11Device11_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem cMF_upper3101ProjectionD11Device11_right : cFastB 20 20 6 93 20 20 = 105 := by decide +kernel
private theorem root_upper3101ProjectionD11Device11_right : Nat.sqrt 105 = 10 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device11_right : buildCMid 20 20 6 93 (nmin (73 + 1) 20) 0 = cML_upper3101ProjectionD11Device11_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device11_right : buildRInf 2 105 200 1 = rIL_upper3101ProjectionD11Device11_right := by decide +kernel
private theorem upper3101ProjectionD11Device11_right_0 : pluckerChunk 73 20 20 6 93 2 10 cML_upper3101ProjectionD11Device11_right rIL_upper3101ProjectionD11Device11_right 105 26 87 0 0 = (85201, 485619) := by decide +kernel
private theorem upper3101ProjectionD11Device11_right_1 : pluckerChunk 73 20 20 6 93 2 10 cML_upper3101ProjectionD11Device11_right rIL_upper3101ProjectionD11Device11_right 105 26 61 85201 485619 = (200070, 2860468) := by decide +kernel
private theorem upper3101ProjectionD11Device11_right_2 : pluckerChunk 73 20 20 6 93 2 10 cML_upper3101ProjectionD11Device11_right rIL_upper3101ProjectionD11Device11_right 105 26 35 200070 2860468 = (244236, 4829046) := by decide +kernel
private theorem upper3101ProjectionD11Device11_right_3 : pluckerChunk 73 20 20 6 93 2 10 cML_upper3101ProjectionD11Device11_right rIL_upper3101ProjectionD11Device11_right 105 26 9 244236 4829046 = (245536, 4912501) := by decide +kernel
private theorem upper3101ProjectionD11Device11_right_4 : pluckerChunk 73 20 20 6 93 2 10 cML_upper3101ProjectionD11Device11_right rIL_upper3101ProjectionD11Device11_right 105 9 0 245536 4912501 = (245536, 4912501) := by decide +kernel
private theorem upper3101ProjectionD11Device11_right : pluckerUGFast 73 20 20 6 93 2 = (245536, 4912501) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device11_right root_upper3101ProjectionD11Device11_right cm_upper3101ProjectionD11Device11_right rl_upper3101ProjectionD11Device11_right
  rw [show 20 + 93 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device11_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device11_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device11_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device11_right_3]
  exact upper3101ProjectionD11Device11_right_4
private def cML_upper3101ProjectionD11Device11_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 90, 95, 99, 102, 104]
private def rIL_upper3101ProjectionD11Device11_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem cMF_upper3101ProjectionD11Device11_left : cFastB 20 20 6 93 20 20 = 105 := by decide +kernel
private theorem root_upper3101ProjectionD11Device11_left : Nat.sqrt 105 = 10 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device11_left : buildCMid 20 20 6 93 (nmin (73 + 1) 20) 0 = cML_upper3101ProjectionD11Device11_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device11_left : buildRInf 6 105 200 1 = rIL_upper3101ProjectionD11Device11_left := by decide +kernel
private theorem upper3101ProjectionD11Device11_left_0 : pluckerChunk 73 20 20 6 93 6 10 cML_upper3101ProjectionD11Device11_left rIL_upper3101ProjectionD11Device11_left 105 26 87 0 0 = (79098, 787986) := by decide +kernel
private theorem upper3101ProjectionD11Device11_left_1 : pluckerChunk 73 20 20 6 93 6 10 cML_upper3101ProjectionD11Device11_left rIL_upper3101ProjectionD11Device11_left 105 26 61 79098 787986 = (177859, 3399803) := by decide +kernel
private theorem upper3101ProjectionD11Device11_left_2 : pluckerChunk 73 20 20 6 93 6 10 cML_upper3101ProjectionD11Device11_left rIL_upper3101ProjectionD11Device11_left 105 26 35 177859 3399803 = (206540, 4814821) := by decide +kernel
private theorem upper3101ProjectionD11Device11_left_3 : pluckerChunk 73 20 20 6 93 6 10 cML_upper3101ProjectionD11Device11_left rIL_upper3101ProjectionD11Device11_left 105 26 9 206540 4814821 = (206552, 4815676) := by decide +kernel
private theorem upper3101ProjectionD11Device11_left_4 : pluckerChunk 73 20 20 6 93 6 10 cML_upper3101ProjectionD11Device11_left rIL_upper3101ProjectionD11Device11_left 105 9 0 206552 4815676 = (206552, 4815676) := by decide +kernel
private theorem upper3101ProjectionD11Device11_left : pluckerUGFast 73 20 20 6 93 6 = (206552, 4815676) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device11_left root_upper3101ProjectionD11Device11_left cm_upper3101ProjectionD11Device11_left rl_upper3101ProjectionD11Device11_left
  rw [show 20 + 93 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device11_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device11_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device11_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device11_left_3]
  exact upper3101ProjectionD11Device11_left_4
theorem upper3101ProjectionD11Device11_ok : proved 3101 3200 upper3101ProjectionD11Device11 := by
  change skewCheck 3101 3200 8500000 6 ⟨53,73,20,20,6,2,117⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device11_count upper3101ProjectionD11Device11_rank upper3101ProjectionD11Device11_left upper3101ProjectionD11Device11_right (by decide +kernel)

def upper3101ProjectionD11Device12 : Device := ⟨⟨48,66,18,18,6,1,101⟩, 8500000, 6⟩
private theorem upper3101ProjectionD11Device12_count : triStatsFast 66 18 18 6 = (5278, 197106, 58450) := by decide +kernel
private theorem upper3101ProjectionD11Device12_rank_0 : triRankChunk 48 18 18 6 67 0 0 = 75607 := by decide +kernel
private theorem upper3101ProjectionD11Device12_rank : triRankFastB 48 66 18 18 6 = 75607 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device12_rank_0
private def cML_upper3101ProjectionD11Device12_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_upper3101ProjectionD11Device12_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_upper3101ProjectionD11Device12_right : cFastB 18 18 6 84 18 18 = 91 := by decide +kernel
private theorem root_upper3101ProjectionD11Device12_right : Nat.sqrt 91 = 9 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device12_right : buildCMid 18 18 6 84 (nmin (66 + 1) 18) 0 = cML_upper3101ProjectionD11Device12_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device12_right : buildRInf 1 91 200 1 = rIL_upper3101ProjectionD11Device12_right := by decide +kernel
private theorem upper3101ProjectionD11Device12_right_0 : pluckerChunk 66 18 18 6 84 1 9 cML_upper3101ProjectionD11Device12_right rIL_upper3101ProjectionD11Device12_right 91 26 76 0 0 = (72262, 350078) := by decide +kernel
private theorem upper3101ProjectionD11Device12_right_1 : pluckerChunk 66 18 18 6 84 1 9 cML_upper3101ProjectionD11Device12_right rIL_upper3101ProjectionD11Device12_right 91 26 50 72262 350078 = (158067, 2084233) := by decide +kernel
private theorem upper3101ProjectionD11Device12_right_2 : pluckerChunk 66 18 18 6 84 1 9 cML_upper3101ProjectionD11Device12_right rIL_upper3101ProjectionD11Device12_right 91 26 24 158067 2084233 = (183512, 3176143) := by decide +kernel
private theorem upper3101ProjectionD11Device12_right_3 : pluckerChunk 66 18 18 6 84 1 9 cML_upper3101ProjectionD11Device12_right rIL_upper3101ProjectionD11Device12_right 91 24 0 183512 3176143 = (183572, 3179914) := by decide +kernel
private theorem upper3101ProjectionD11Device12_right : pluckerUGFast 66 18 18 6 84 1 = (183572, 3179914) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device12_right root_upper3101ProjectionD11Device12_right cm_upper3101ProjectionD11Device12_right rl_upper3101ProjectionD11Device12_right
  rw [show 18 + 84 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device12_right_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device12_right_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device12_right_2]
  exact upper3101ProjectionD11Device12_right_3
private def cML_upper3101ProjectionD11Device12_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_upper3101ProjectionD11Device12_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81]
private theorem cMF_upper3101ProjectionD11Device12_left : cFastB 18 18 6 84 18 18 = 91 := by decide +kernel
private theorem root_upper3101ProjectionD11Device12_left : Nat.sqrt 91 = 9 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device12_left : buildCMid 18 18 6 84 (nmin (66 + 1) 18) 0 = cML_upper3101ProjectionD11Device12_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device12_left : buildRInf 6 91 200 1 = rIL_upper3101ProjectionD11Device12_left := by decide +kernel
private theorem upper3101ProjectionD11Device12_left_0 : pluckerChunk 66 18 18 6 84 6 9 cML_upper3101ProjectionD11Device12_left rIL_upper3101ProjectionD11Device12_left 91 26 76 0 0 = (64712, 675408) := by decide +kernel
private theorem upper3101ProjectionD11Device12_left_1 : pluckerChunk 66 18 18 6 84 6 9 cML_upper3101ProjectionD11Device12_left rIL_upper3101ProjectionD11Device12_left 91 26 50 64712 675408 = (132221, 2543391) := by decide +kernel
private theorem upper3101ProjectionD11Device12_left_2 : pluckerChunk 66 18 18 6 84 6 9 cML_upper3101ProjectionD11Device12_left rIL_upper3101ProjectionD11Device12_left 91 26 24 132221 2543391 = (143552, 3093699) := by decide +kernel
private theorem upper3101ProjectionD11Device12_left_3 : pluckerChunk 66 18 18 6 84 6 9 cML_upper3101ProjectionD11Device12_left rIL_upper3101ProjectionD11Device12_left 91 24 0 143552 3093699 = (143552, 3093699) := by decide +kernel
private theorem upper3101ProjectionD11Device12_left : pluckerUGFast 66 18 18 6 84 6 = (143552, 3093699) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device12_left root_upper3101ProjectionD11Device12_left cm_upper3101ProjectionD11Device12_left rl_upper3101ProjectionD11Device12_left
  rw [show 18 + 84 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device12_left_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device12_left_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device12_left_2]
  exact upper3101ProjectionD11Device12_left_3
theorem upper3101ProjectionD11Device12_ok : proved 3101 3200 upper3101ProjectionD11Device12 := by
  change skewCheck 3101 3200 8500000 6 ⟨48,66,18,18,6,1,101⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device12_count upper3101ProjectionD11Device12_rank upper3101ProjectionD11Device12_left upper3101ProjectionD11Device12_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper3101ProjectionD11Device13 : Device := ⟨⟨62,85,24,24,8,10,743⟩, 8500000, 8⟩
private theorem upper3101ProjectionD11Device13_count : triStatsFast 85 24 24 8 = (11322, 546771, 167580) := by decide +kernel
private theorem upper3101ProjectionD11Device13_rank_0 : triRankChunk 62 24 24 8 70 16 0 = 170967 := by decide +kernel
private theorem upper3101ProjectionD11Device13_rank_1 : triRankChunk 62 24 24 8 16 0 170967 = 208305 := by decide +kernel
private theorem upper3101ProjectionD11Device13_rank : triRankFastB 62 85 24 24 8 = 208305 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device13_rank_0]
  exact upper3101ProjectionD11Device13_rank_1
private def cML_upper3101ProjectionD11Device13_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 125, 132, 138, 143, 147, 150, 152]
private def rIL_upper3101ProjectionD11Device13_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141]
private theorem cMF_upper3101ProjectionD11Device13_right : cFastB 24 24 8 109 24 24 = 153 := by decide +kernel
private theorem root_upper3101ProjectionD11Device13_right : Nat.sqrt 153 = 12 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device13_right : buildCMid 24 24 8 109 (nmin (85 + 1) 24) 0 = cML_upper3101ProjectionD11Device13_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device13_right : buildRInf 10 153 200 1 = rIL_upper3101ProjectionD11Device13_right := by decide +kernel
private theorem upper3101ProjectionD11Device13_right_0 : pluckerChunk 85 24 24 8 109 10 12 cML_upper3101ProjectionD11Device13_right rIL_upper3101ProjectionD11Device13_right 153 26 107 0 0 = (105205, 1380238) := by decide +kernel
private theorem upper3101ProjectionD11Device13_right_1 : pluckerChunk 85 24 24 8 109 10 12 cML_upper3101ProjectionD11Device13_right rIL_upper3101ProjectionD11Device13_right 153 26 81 105205 1380238 = (286515, 6346610) := by decide +kernel
private theorem upper3101ProjectionD11Device13_right_2 : pluckerChunk 85 24 24 8 109 10 12 cML_upper3101ProjectionD11Device13_right rIL_upper3101ProjectionD11Device13_right 153 26 55 286515 6346610 = (364403, 10398560) := by decide +kernel
private theorem upper3101ProjectionD11Device13_right_3 : pluckerChunk 85 24 24 8 109 10 12 cML_upper3101ProjectionD11Device13_right rIL_upper3101ProjectionD11Device13_right 153 26 29 364403 10398560 = (368609, 10703291) := by decide +kernel
private theorem upper3101ProjectionD11Device13_right_4 : pluckerChunk 85 24 24 8 109 10 12 cML_upper3101ProjectionD11Device13_right rIL_upper3101ProjectionD11Device13_right 153 26 3 368609 10703291 = (368609, 10703291) := by decide +kernel
private theorem upper3101ProjectionD11Device13_right_5 : pluckerChunk 85 24 24 8 109 10 12 cML_upper3101ProjectionD11Device13_right rIL_upper3101ProjectionD11Device13_right 153 3 0 368609 10703291 = (368609, 10703291) := by decide +kernel
private theorem upper3101ProjectionD11Device13_right : pluckerUGFast 85 24 24 8 109 10 = (368609, 10703291) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device13_right root_upper3101ProjectionD11Device13_right cm_upper3101ProjectionD11Device13_right rl_upper3101ProjectionD11Device13_right
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device13_right_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device13_right_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device13_right_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device13_right_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device13_right_4]
  exact upper3101ProjectionD11Device13_right_5
private def cML_upper3101ProjectionD11Device13_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 125, 132, 138, 143, 147, 150, 152]
private def rIL_upper3101ProjectionD11Device13_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148]
private theorem cMF_upper3101ProjectionD11Device13_left : cFastB 24 24 8 109 24 24 = 153 := by decide +kernel
private theorem root_upper3101ProjectionD11Device13_left : Nat.sqrt 153 = 12 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device13_left : buildCMid 24 24 8 109 (nmin (85 + 1) 24) 0 = cML_upper3101ProjectionD11Device13_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device13_left : buildRInf 8 153 200 1 = rIL_upper3101ProjectionD11Device13_left := by decide +kernel
private theorem upper3101ProjectionD11Device13_left_0 : pluckerChunk 85 24 24 8 109 8 12 cML_upper3101ProjectionD11Device13_left rIL_upper3101ProjectionD11Device13_left 153 26 107 0 0 = (108514, 1205941) := by decide +kernel
private theorem upper3101ProjectionD11Device13_left_1 : pluckerChunk 85 24 24 8 109 8 12 cML_upper3101ProjectionD11Device13_left rIL_upper3101ProjectionD11Device13_left 153 26 81 108514 1205941 = (298532, 6001671) := by decide +kernel
private theorem upper3101ProjectionD11Device13_left_2 : pluckerChunk 85 24 24 8 109 8 12 cML_upper3101ProjectionD11Device13_left rIL_upper3101ProjectionD11Device13_left 153 26 55 298532 6001671 = (385151, 10335592) := by decide +kernel
private theorem upper3101ProjectionD11Device13_left_3 : pluckerChunk 85 24 24 8 109 8 12 cML_upper3101ProjectionD11Device13_left rIL_upper3101ProjectionD11Device13_left 153 26 29 385151 10335592 = (392046, 10821735) := by decide +kernel
private theorem upper3101ProjectionD11Device13_left_4 : pluckerChunk 85 24 24 8 109 8 12 cML_upper3101ProjectionD11Device13_left rIL_upper3101ProjectionD11Device13_left 153 26 3 392046 10821735 = (392046, 10821735) := by decide +kernel
private theorem upper3101ProjectionD11Device13_left_5 : pluckerChunk 85 24 24 8 109 8 12 cML_upper3101ProjectionD11Device13_left rIL_upper3101ProjectionD11Device13_left 153 3 0 392046 10821735 = (392046, 10821735) := by decide +kernel
private theorem upper3101ProjectionD11Device13_left : pluckerUGFast 85 24 24 8 109 8 = (392046, 10821735) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device13_left root_upper3101ProjectionD11Device13_left cm_upper3101ProjectionD11Device13_left rl_upper3101ProjectionD11Device13_left
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device13_left_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device13_left_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device13_left_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device13_left_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device13_left_4]
  exact upper3101ProjectionD11Device13_left_5
theorem upper3101ProjectionD11Device13_ok : proved 3101 3200 upper3101ProjectionD11Device13 := by
  change skewCheck 3101 3200 8500000 8 ⟨62,85,24,24,8,10,743⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device13_count upper3101ProjectionD11Device13_rank upper3101ProjectionD11Device13_left upper3101ProjectionD11Device13_right (by decide +kernel)

def upper3101ProjectionD11Device14 : Device := ⟨⟨81,111,32,32,13,22,236⟩, 239, 3⟩
private theorem upper3101ProjectionD11Device14_count : triStatsFast 111 32 32 13 = (26880, 1699950, 547260) := by decide +kernel
private theorem upper3101ProjectionD11Device14_rank_0 : triRankChunk 81 32 32 13 70 42 0 = 252034 := by decide +kernel
private theorem upper3101ProjectionD11Device14_rank_1 : triRankChunk 81 32 32 13 42 0 252034 = 641164 := by decide +kernel
private theorem upper3101ProjectionD11Device14_rank : triRankFastB 81 111 32 32 13 = 641164 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device14_rank_0]
  exact upper3101ProjectionD11Device14_rank_1
private def cML_upper3101ProjectionD11Device14_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_upper3101ProjectionD11Device14_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_upper3101ProjectionD11Device14_right : cFastB 32 32 13 143 32 32 = 280 := by decide +kernel
private theorem root_upper3101ProjectionD11Device14_right : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device14_right : buildCMid 32 32 13 143 (nmin (111 + 1) 32) 0 = cML_upper3101ProjectionD11Device14_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device14_right : buildRInf 22 280 200 1 = rIL_upper3101ProjectionD11Device14_right := by decide +kernel
private theorem upper3101ProjectionD11Device14_right_0 : pluckerChunk 111 32 32 13 143 22 16 cML_upper3101ProjectionD11Device14_right rIL_upper3101ProjectionD11Device14_right 280 26 149 0 0 = (134638, 3345726) := by decide +kernel
private theorem upper3101ProjectionD11Device14_right_1 : pluckerChunk 111 32 32 13 143 22 16 cML_upper3101ProjectionD11Device14_right rIL_upper3101ProjectionD11Device14_right 280 26 123 134638 3345726 = (569300, 17946174) := by decide +kernel
private theorem upper3101ProjectionD11Device14_right_2 : pluckerChunk 111 32 32 13 143 22 16 cML_upper3101ProjectionD11Device14_right rIL_upper3101ProjectionD11Device14_right 280 26 97 569300 17946174 = (837750, 33511984) := by decide +kernel
private theorem upper3101ProjectionD11Device14_right_3 : pluckerChunk 111 32 32 13 143 22 16 cML_upper3101ProjectionD11Device14_right rIL_upper3101ProjectionD11Device14_right 280 26 71 837750 33511984 = (920084, 40232862) := by decide +kernel
private theorem upper3101ProjectionD11Device14_right_4 : pluckerChunk 111 32 32 13 143 22 16 cML_upper3101ProjectionD11Device14_right rIL_upper3101ProjectionD11Device14_right 280 26 45 920084 40232862 = (920445, 40270701) := by decide +kernel
private theorem upper3101ProjectionD11Device14_right_5 : pluckerChunk 111 32 32 13 143 22 16 cML_upper3101ProjectionD11Device14_right rIL_upper3101ProjectionD11Device14_right 280 26 19 920445 40270701 = (920445, 40270701) := by decide +kernel
private theorem upper3101ProjectionD11Device14_right_6 : pluckerChunk 111 32 32 13 143 22 16 cML_upper3101ProjectionD11Device14_right rIL_upper3101ProjectionD11Device14_right 280 19 0 920445 40270701 = (920445, 40270701) := by decide +kernel
private theorem upper3101ProjectionD11Device14_right : pluckerUGFast 111 32 32 13 143 22 = (920445, 40270701) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device14_right root_upper3101ProjectionD11Device14_right cm_upper3101ProjectionD11Device14_right rl_upper3101ProjectionD11Device14_right
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device14_right_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device14_right_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device14_right_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device14_right_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device14_right_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device14_right_5]
  exact upper3101ProjectionD11Device14_right_6
private def cML_upper3101ProjectionD11Device14_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_upper3101ProjectionD11Device14_left : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271]
private theorem cMF_upper3101ProjectionD11Device14_left : cFastB 32 32 13 143 32 32 = 280 := by decide +kernel
private theorem root_upper3101ProjectionD11Device14_left : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device14_left : buildCMid 32 32 13 143 (nmin (111 + 1) 32) 0 = cML_upper3101ProjectionD11Device14_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device14_left : buildRInf 3 280 200 1 = rIL_upper3101ProjectionD11Device14_left := by decide +kernel
private theorem upper3101ProjectionD11Device14_left_0 : pluckerChunk 111 32 32 13 143 3 16 cML_upper3101ProjectionD11Device14_left rIL_upper3101ProjectionD11Device14_left 280 26 149 0 0 = (167489, 978592) := by decide +kernel
private theorem upper3101ProjectionD11Device14_left_1 : pluckerChunk 111 32 32 13 143 3 16 cML_upper3101ProjectionD11Device14_left rIL_upper3101ProjectionD11Device14_left 280 26 123 167489 978592 = (750487, 8346028) := by decide +kernel
private theorem upper3101ProjectionD11Device14_left_2 : pluckerChunk 111 32 32 13 143 3 16 cML_upper3101ProjectionD11Device14_left rIL_upper3101ProjectionD11Device14_left 280 26 97 750487 8346028 = (1188286, 23635389) := by decide +kernel
private theorem upper3101ProjectionD11Device14_left_3 : pluckerChunk 111 32 32 13 143 3 16 cML_upper3101ProjectionD11Device14_left rIL_upper3101ProjectionD11Device14_left 280 26 71 1188286 23635389 = (1436820, 38598051) := by decide +kernel
private theorem upper3101ProjectionD11Device14_left_4 : pluckerChunk 111 32 32 13 143 3 16 cML_upper3101ProjectionD11Device14_left rIL_upper3101ProjectionD11Device14_left 280 26 45 1436820 38598051 = (1505870, 44339465) := by decide +kernel
private theorem upper3101ProjectionD11Device14_left_5 : pluckerChunk 111 32 32 13 143 3 16 cML_upper3101ProjectionD11Device14_left rIL_upper3101ProjectionD11Device14_left 280 26 19 1505870 44339465 = (1506334, 44387958) := by decide +kernel
private theorem upper3101ProjectionD11Device14_left_6 : pluckerChunk 111 32 32 13 143 3 16 cML_upper3101ProjectionD11Device14_left rIL_upper3101ProjectionD11Device14_left 280 19 0 1506334 44387958 = (1506334, 44387958) := by decide +kernel
private theorem upper3101ProjectionD11Device14_left : pluckerUGFast 111 32 32 13 143 3 = (1506334, 44387958) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device14_left root_upper3101ProjectionD11Device14_left cm_upper3101ProjectionD11Device14_left rl_upper3101ProjectionD11Device14_left
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device14_left_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device14_left_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device14_left_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device14_left_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device14_left_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device14_left_5]
  exact upper3101ProjectionD11Device14_left_6
theorem upper3101ProjectionD11Device14_ok : proved 3101 3200 upper3101ProjectionD11Device14 := by
  change skewCheck 3101 3200 239 3 ⟨81,111,32,32,13,22,236⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device14_count upper3101ProjectionD11Device14_rank upper3101ProjectionD11Device14_left upper3101ProjectionD11Device14_right (by decide +kernel)

def upper3101ProjectionD11Device15 : Device := ⟨⟨69,94,30,30,13,6,66⟩, 179, 2⟩
private theorem upper3101ProjectionD11Device15_count : triStatsFast 94 30 30 13 = (20160, 1093281, 386162) := by decide +kernel
private theorem upper3101ProjectionD11Device15_rank_0 : triRankChunk 69 30 30 13 70 25 0 = 274715 := by decide +kernel
private theorem upper3101ProjectionD11Device15_rank_1 : triRankChunk 69 30 30 13 25 0 274715 = 406399 := by decide +kernel
private theorem upper3101ProjectionD11Device15_rank : triRankFastB 69 94 30 30 13 = 406399 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device15_rank_0]
  exact upper3101ProjectionD11Device15_rank_1
private def cML_upper3101ProjectionD11Device15_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_upper3101ProjectionD11Device15_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243]
private theorem cMF_upper3101ProjectionD11Device15_right : cFastB 30 30 13 124 30 30 = 252 := by decide +kernel
private theorem root_upper3101ProjectionD11Device15_right : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device15_right : buildCMid 30 30 13 124 (nmin (94 + 1) 30) 0 = cML_upper3101ProjectionD11Device15_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device15_right : buildRInf 6 252 200 1 = rIL_upper3101ProjectionD11Device15_right := by decide +kernel
private theorem upper3101ProjectionD11Device15_right_0 : pluckerChunk 94 30 30 13 124 6 15 cML_upper3101ProjectionD11Device15_right rIL_upper3101ProjectionD11Device15_right 252 26 128 0 0 = (132909, 1176279) := by decide +kernel
private theorem upper3101ProjectionD11Device15_right_1 : pluckerChunk 94 30 30 13 124 6 15 cML_upper3101ProjectionD11Device15_right rIL_upper3101ProjectionD11Device15_right 252 26 102 132909 1176279 = (530518, 8168567) := by decide +kernel
private theorem upper3101ProjectionD11Device15_right_2 : pluckerChunk 94 30 30 13 124 6 15 cML_upper3101ProjectionD11Device15_right rIL_upper3101ProjectionD11Device15_right 252 26 76 530518 8168567 = (772240, 18256307) := by decide +kernel
private theorem upper3101ProjectionD11Device15_right_3 : pluckerChunk 94 30 30 13 124 6 15 cML_upper3101ProjectionD11Device15_right rIL_upper3101ProjectionD11Device15_right 252 26 50 772240 18256307 = (847376, 23149484) := by decide +kernel
private theorem upper3101ProjectionD11Device15_right_4 : pluckerChunk 94 30 30 13 124 6 15 cML_upper3101ProjectionD11Device15_right rIL_upper3101ProjectionD11Device15_right 252 26 24 847376 23149484 = (848149, 23216281) := by decide +kernel
private theorem upper3101ProjectionD11Device15_right_5 : pluckerChunk 94 30 30 13 124 6 15 cML_upper3101ProjectionD11Device15_right rIL_upper3101ProjectionD11Device15_right 252 24 0 848149 23216281 = (848149, 23216281) := by decide +kernel
private theorem upper3101ProjectionD11Device15_right : pluckerUGFast 94 30 30 13 124 6 = (848149, 23216281) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device15_right root_upper3101ProjectionD11Device15_right cm_upper3101ProjectionD11Device15_right rl_upper3101ProjectionD11Device15_right
  rw [show 30 + 124 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device15_right_0]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device15_right_1]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device15_right_2]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device15_right_3]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device15_right_4]
  exact upper3101ProjectionD11Device15_right_5
private def cML_upper3101ProjectionD11Device15_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_upper3101ProjectionD11Device15_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247]
private theorem cMF_upper3101ProjectionD11Device15_left : cFastB 30 30 13 124 30 30 = 252 := by decide +kernel
private theorem root_upper3101ProjectionD11Device15_left : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device15_left : buildCMid 30 30 13 124 (nmin (94 + 1) 30) 0 = cML_upper3101ProjectionD11Device15_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device15_left : buildRInf 2 252 200 1 = rIL_upper3101ProjectionD11Device15_left := by decide +kernel
private theorem upper3101ProjectionD11Device15_left_0 : pluckerChunk 94 30 30 13 124 2 15 cML_upper3101ProjectionD11Device15_left rIL_upper3101ProjectionD11Device15_left 252 26 128 0 0 = (139825, 677935) := by decide +kernel
private theorem upper3101ProjectionD11Device15_left_1 : pluckerChunk 94 30 30 13 124 2 15 cML_upper3101ProjectionD11Device15_left rIL_upper3101ProjectionD11Device15_left 252 26 102 139825 677935 = (574409, 5903535) := by decide +kernel
private theorem upper3101ProjectionD11Device15_left_2 : pluckerChunk 94 30 30 13 124 2 15 cML_upper3101ProjectionD11Device15_left rIL_upper3101ProjectionD11Device15_left 252 26 76 574409 5903535 = (863862, 15884991) := by decide +kernel
private theorem upper3101ProjectionD11Device15_left_3 : pluckerChunk 94 30 30 13 124 2 15 cML_upper3101ProjectionD11Device15_left rIL_upper3101ProjectionD11Device15_left 252 26 50 863862 15884991 = (983934, 22931882) := by decide +kernel
private theorem upper3101ProjectionD11Device15_left_4 : pluckerChunk 94 30 30 13 124 2 15 cML_upper3101ProjectionD11Device15_left rIL_upper3101ProjectionD11Device15_left 252 26 24 983934 22931882 = (992458, 23604354) := by decide +kernel
private theorem upper3101ProjectionD11Device15_left_5 : pluckerChunk 94 30 30 13 124 2 15 cML_upper3101ProjectionD11Device15_left rIL_upper3101ProjectionD11Device15_left 252 24 0 992458 23604354 = (992458, 23604354) := by decide +kernel
private theorem upper3101ProjectionD11Device15_left : pluckerUGFast 94 30 30 13 124 2 = (992458, 23604354) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device15_left root_upper3101ProjectionD11Device15_left cm_upper3101ProjectionD11Device15_left rl_upper3101ProjectionD11Device15_left
  rw [show 30 + 124 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device15_left_0]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device15_left_1]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device15_left_2]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device15_left_3]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device15_left_4]
  exact upper3101ProjectionD11Device15_left_5
theorem upper3101ProjectionD11Device15_ok : proved 3101 3200 upper3101ProjectionD11Device15 := by
  change skewCheck 3101 3200 179 2 ⟨69,94,30,30,13,6,66⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device15_count upper3101ProjectionD11Device15_rank upper3101ProjectionD11Device15_left upper3101ProjectionD11Device15_right (by decide +kernel)

def upper3101ProjectionD11Device16 : Device := ⟨⟨49,67,20,20,8,3,74⟩, 119, 1⟩
private theorem upper3101ProjectionD11Device16_count : triStatsFast 67 20 20 8 = (6786, 260052, 85626) := by decide +kernel
private theorem upper3101ProjectionD11Device16_rank_0 : triRankChunk 49 20 20 8 68 0 0 = 98324 := by decide +kernel
private theorem upper3101ProjectionD11Device16_rank : triRankFastB 49 67 20 20 8 = 98324 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device16_rank_0
private def cML_upper3101ProjectionD11Device16_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_upper3101ProjectionD11Device16_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114]
private theorem cMF_upper3101ProjectionD11Device16_right : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_upper3101ProjectionD11Device16_right : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device16_right : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_upper3101ProjectionD11Device16_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device16_right : buildRInf 3 117 200 1 = rIL_upper3101ProjectionD11Device16_right := by decide +kernel
private theorem upper3101ProjectionD11Device16_right_0 : pluckerChunk 67 20 20 8 87 3 10 cML_upper3101ProjectionD11Device16_right rIL_upper3101ProjectionD11Device16_right 117 26 81 0 0 = (80830, 527110) := by decide +kernel
private theorem upper3101ProjectionD11Device16_right_1 : pluckerChunk 67 20 20 8 87 3 10 cML_upper3101ProjectionD11Device16_right rIL_upper3101ProjectionD11Device16_right 117 26 55 80830 527110 = (187231, 2812757) := by decide +kernel
private theorem upper3101ProjectionD11Device16_right_2 : pluckerChunk 67 20 20 8 87 3 10 cML_upper3101ProjectionD11Device16_right rIL_upper3101ProjectionD11Device16_right 117 26 29 187231 2812757 = (216528, 4100587) := by decide +kernel
private theorem upper3101ProjectionD11Device16_right_3 : pluckerChunk 67 20 20 8 87 3 10 cML_upper3101ProjectionD11Device16_right rIL_upper3101ProjectionD11Device16_right 117 26 3 216528 4100587 = (216548, 4101886) := by decide +kernel
private theorem upper3101ProjectionD11Device16_right_4 : pluckerChunk 67 20 20 8 87 3 10 cML_upper3101ProjectionD11Device16_right rIL_upper3101ProjectionD11Device16_right 117 3 0 216548 4101886 = (216548, 4101886) := by decide +kernel
private theorem upper3101ProjectionD11Device16_right : pluckerUGFast 67 20 20 8 87 3 = (216548, 4101886) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device16_right root_upper3101ProjectionD11Device16_right cm_upper3101ProjectionD11Device16_right rl_upper3101ProjectionD11Device16_right
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device16_right_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device16_right_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device16_right_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device16_right_3]
  exact upper3101ProjectionD11Device16_right_4
private def cML_upper3101ProjectionD11Device16_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_upper3101ProjectionD11Device16_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_upper3101ProjectionD11Device16_left : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_upper3101ProjectionD11Device16_left : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device16_left : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_upper3101ProjectionD11Device16_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device16_left : buildRInf 1 117 200 1 = rIL_upper3101ProjectionD11Device16_left := by decide +kernel
private theorem upper3101ProjectionD11Device16_left_0 : pluckerChunk 67 20 20 8 87 1 10 cML_upper3101ProjectionD11Device16_left rIL_upper3101ProjectionD11Device16_left 117 26 81 0 0 = (84219, 363817) := by decide +kernel
private theorem upper3101ProjectionD11Device16_left_1 : pluckerChunk 67 20 20 8 87 1 10 cML_upper3101ProjectionD11Device16_left rIL_upper3101ProjectionD11Device16_left 117 26 55 84219 363817 = (202187, 2467308) := by decide +kernel
private theorem upper3101ProjectionD11Device16_left_2 : pluckerChunk 67 20 20 8 87 1 10 cML_upper3101ProjectionD11Device16_left rIL_upper3101ProjectionD11Device16_left 117 26 29 202187 2467308 = (242339, 4110270) := by decide +kernel
private theorem upper3101ProjectionD11Device16_left_3 : pluckerChunk 67 20 20 8 87 1 10 cML_upper3101ProjectionD11Device16_left rIL_upper3101ProjectionD11Device16_left 117 26 3 242339 4110270 = (242888, 4143363) := by decide +kernel
private theorem upper3101ProjectionD11Device16_left_4 : pluckerChunk 67 20 20 8 87 1 10 cML_upper3101ProjectionD11Device16_left rIL_upper3101ProjectionD11Device16_left 117 3 0 242888 4143363 = (242888, 4143363) := by decide +kernel
private theorem upper3101ProjectionD11Device16_left : pluckerUGFast 67 20 20 8 87 1 = (242888, 4143363) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device16_left root_upper3101ProjectionD11Device16_left cm_upper3101ProjectionD11Device16_left rl_upper3101ProjectionD11Device16_left
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device16_left_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device16_left_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device16_left_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device16_left_3]
  exact upper3101ProjectionD11Device16_left_4
theorem upper3101ProjectionD11Device16_ok : proved 3101 3200 upper3101ProjectionD11Device16 := by
  change skewCheck 3101 3200 119 1 ⟨49,67,20,20,8,3,74⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device16_count upper3101ProjectionD11Device16_rank upper3101ProjectionD11Device16_left upper3101ProjectionD11Device16_right (by decide +kernel)

def upper3101ProjectionD11Device17 : Device := ⟨⟨41,56,16,16,6,1,73⟩, 119, 1⟩
private theorem upper3101ProjectionD11Device17_count : triStatsFast 56 16 16 6 = (3773, 120197, 37681) := by decide +kernel
private theorem upper3101ProjectionD11Device17_rank_0 : triRankChunk 41 16 16 6 57 0 0 = 46312 := by decide +kernel
private theorem upper3101ProjectionD11Device17_rank : triRankFastB 41 56 16 16 6 = 46312 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device17_rank_0
private def cML_upper3101ProjectionD11Device17_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_upper3101ProjectionD11Device17_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_upper3101ProjectionD11Device17_right : cFastB 16 16 6 72 16 16 = 77 := by decide +kernel
private theorem root_upper3101ProjectionD11Device17_right : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device17_right : buildCMid 16 16 6 72 (nmin (56 + 1) 16) 0 = cML_upper3101ProjectionD11Device17_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device17_right : buildRInf 1 77 200 1 = rIL_upper3101ProjectionD11Device17_right := by decide +kernel
private theorem upper3101ProjectionD11Device17_right_0 : pluckerChunk 56 16 16 6 72 1 8 cML_upper3101ProjectionD11Device17_right rIL_upper3101ProjectionD11Device17_right 77 26 62 0 0 = (53906, 281914) := by decide +kernel
private theorem upper3101ProjectionD11Device17_right_1 : pluckerChunk 56 16 16 6 72 1 8 cML_upper3101ProjectionD11Device17_right rIL_upper3101ProjectionD11Device17_right 77 26 36 53906 281914 = (104588, 1368970) := by decide +kernel
private theorem upper3101ProjectionD11Device17_right_2 : pluckerChunk 56 16 16 6 72 1 8 cML_upper3101ProjectionD11Device17_right rIL_upper3101ProjectionD11Device17_right 77 26 10 104588 1368970 = (110986, 1634177) := by decide +kernel
private theorem upper3101ProjectionD11Device17_right_3 : pluckerChunk 56 16 16 6 72 1 8 cML_upper3101ProjectionD11Device17_right rIL_upper3101ProjectionD11Device17_right 77 10 0 110986 1634177 = (110986, 1634177) := by decide +kernel
private theorem upper3101ProjectionD11Device17_right : pluckerUGFast 56 16 16 6 72 1 = (110986, 1634177) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device17_right root_upper3101ProjectionD11Device17_right cm_upper3101ProjectionD11Device17_right rl_upper3101ProjectionD11Device17_right
  rw [show 16 + 72 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device17_right_0]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device17_right_1]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device17_right_2]
  exact upper3101ProjectionD11Device17_right_3
private def cML_upper3101ProjectionD11Device17_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_upper3101ProjectionD11Device17_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_upper3101ProjectionD11Device17_left : cFastB 16 16 6 72 16 16 = 77 := by decide +kernel
private theorem root_upper3101ProjectionD11Device17_left : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device17_left : buildCMid 16 16 6 72 (nmin (56 + 1) 16) 0 = cML_upper3101ProjectionD11Device17_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device17_left : buildRInf 1 77 200 1 = rIL_upper3101ProjectionD11Device17_left := by decide +kernel
private theorem upper3101ProjectionD11Device17_left_0 : pluckerChunk 56 16 16 6 72 1 8 cML_upper3101ProjectionD11Device17_left rIL_upper3101ProjectionD11Device17_left 77 26 62 0 0 = (53906, 281914) := by decide +kernel
private theorem upper3101ProjectionD11Device17_left_1 : pluckerChunk 56 16 16 6 72 1 8 cML_upper3101ProjectionD11Device17_left rIL_upper3101ProjectionD11Device17_left 77 26 36 53906 281914 = (104588, 1368970) := by decide +kernel
private theorem upper3101ProjectionD11Device17_left_2 : pluckerChunk 56 16 16 6 72 1 8 cML_upper3101ProjectionD11Device17_left rIL_upper3101ProjectionD11Device17_left 77 26 10 104588 1368970 = (110986, 1634177) := by decide +kernel
private theorem upper3101ProjectionD11Device17_left_3 : pluckerChunk 56 16 16 6 72 1 8 cML_upper3101ProjectionD11Device17_left rIL_upper3101ProjectionD11Device17_left 77 10 0 110986 1634177 = (110986, 1634177) := by decide +kernel
private theorem upper3101ProjectionD11Device17_left : pluckerUGFast 56 16 16 6 72 1 = (110986, 1634177) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device17_left root_upper3101ProjectionD11Device17_left cm_upper3101ProjectionD11Device17_left rl_upper3101ProjectionD11Device17_left
  rw [show 16 + 72 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device17_left_0]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device17_left_1]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device17_left_2]
  exact upper3101ProjectionD11Device17_left_3
theorem upper3101ProjectionD11Device17_ok : proved 3101 3200 upper3101ProjectionD11Device17 := by
  change skewCheck 3101 3200 119 1 ⟨41,56,16,16,6,1,73⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device17_count upper3101ProjectionD11Device17_rank upper3101ProjectionD11Device17_left upper3101ProjectionD11Device17_right (by decide +kernel)

def upper3101ProjectionD11Device18 : Device := ⟨⟨70,96,27,27,10,18,443⟩, 179, 2⟩
private theorem upper3101ProjectionD11Device18_count : triStatsFast 96 27 27 10 = (16533, 901527, 280181) := by decide +kernel
private theorem upper3101ProjectionD11Device18_rank_0 : triRankChunk 70 27 27 10 70 27 0 = 204677 := by decide +kernel
private theorem upper3101ProjectionD11Device18_rank_1 : triRankChunk 70 27 27 10 27 0 204677 = 342650 := by decide +kernel
private theorem upper3101ProjectionD11Device18_rank : triRankFastB 70 96 27 27 10 = 342650 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device18_rank_0]
  exact upper3101ProjectionD11Device18_rank_1
private def cML_upper3101ProjectionD11Device18_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_upper3101ProjectionD11Device18_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem cMF_upper3101ProjectionD11Device18_right : cFastB 27 27 10 123 27 27 = 198 := by decide +kernel
private theorem root_upper3101ProjectionD11Device18_right : Nat.sqrt 198 = 14 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device18_right : buildCMid 27 27 10 123 (nmin (96 + 1) 27) 0 = cML_upper3101ProjectionD11Device18_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device18_right : buildRInf 18 198 200 1 = rIL_upper3101ProjectionD11Device18_right := by decide +kernel
private theorem upper3101ProjectionD11Device18_right_0 : pluckerChunk 96 27 27 10 123 18 14 cML_upper3101ProjectionD11Device18_right rIL_upper3101ProjectionD11Device18_right 198 26 124 0 0 = (114711, 2397358) := by decide +kernel
private theorem upper3101ProjectionD11Device18_right_1 : pluckerChunk 96 27 27 10 123 18 14 cML_upper3101ProjectionD11Device18_right rIL_upper3101ProjectionD11Device18_right 198 26 98 114711 2397358 = (370480, 10794377) := by decide +kernel
private theorem upper3101ProjectionD11Device18_right_2 : pluckerChunk 96 27 27 10 123 18 14 cML_upper3101ProjectionD11Device18_right rIL_upper3101ProjectionD11Device18_right 198 26 72 370480 10794377 = (493122, 17880164) := by decide +kernel
private theorem upper3101ProjectionD11Device18_right_3 : pluckerChunk 96 27 27 10 123 18 14 cML_upper3101ProjectionD11Device18_right rIL_upper3101ProjectionD11Device18_right 198 26 46 493122 17880164 = (506162, 18906440) := by decide +kernel
private theorem upper3101ProjectionD11Device18_right_4 : pluckerChunk 96 27 27 10 123 18 14 cML_upper3101ProjectionD11Device18_right rIL_upper3101ProjectionD11Device18_right 198 26 20 506162 18906440 = (506162, 18906440) := by decide +kernel
private theorem upper3101ProjectionD11Device18_right_5 : pluckerChunk 96 27 27 10 123 18 14 cML_upper3101ProjectionD11Device18_right rIL_upper3101ProjectionD11Device18_right 198 20 0 506162 18906440 = (506162, 18906440) := by decide +kernel
private theorem upper3101ProjectionD11Device18_right : pluckerUGFast 96 27 27 10 123 18 = (506162, 18906440) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device18_right root_upper3101ProjectionD11Device18_right cm_upper3101ProjectionD11Device18_right rl_upper3101ProjectionD11Device18_right
  rw [show 27 + 123 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device18_right_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device18_right_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device18_right_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device18_right_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device18_right_4]
  exact upper3101ProjectionD11Device18_right_5
private def cML_upper3101ProjectionD11Device18_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_upper3101ProjectionD11Device18_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187]
private theorem cMF_upper3101ProjectionD11Device18_left : cFastB 27 27 10 123 27 27 = 198 := by decide +kernel
private theorem root_upper3101ProjectionD11Device18_left : Nat.sqrt 198 = 14 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device18_left : buildCMid 27 27 10 123 (nmin (96 + 1) 27) 0 = cML_upper3101ProjectionD11Device18_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device18_left : buildRInf 2 198 200 1 = rIL_upper3101ProjectionD11Device18_left := by decide +kernel
private theorem upper3101ProjectionD11Device18_left_0 : pluckerChunk 96 27 27 10 123 2 14 cML_upper3101ProjectionD11Device18_left rIL_upper3101ProjectionD11Device18_left 198 26 124 0 0 = (142179, 694386) := by decide +kernel
private theorem upper3101ProjectionD11Device18_left_1 : pluckerChunk 96 27 27 10 123 2 14 cML_upper3101ProjectionD11Device18_left rIL_upper3101ProjectionD11Device18_left 198 26 98 142179 694386 = (495200, 5735568) := by decide +kernel
private theorem upper3101ProjectionD11Device18_left_2 : pluckerChunk 96 27 27 10 123 2 14 cML_upper3101ProjectionD11Device18_left rIL_upper3101ProjectionD11Device18_left 198 26 72 495200 5735568 = (721114, 14394959) := by decide +kernel
private theorem upper3101ProjectionD11Device18_left_3 : pluckerChunk 96 27 27 10 123 2 14 cML_upper3101ProjectionD11Device18_left rIL_upper3101ProjectionD11Device18_left 198 26 46 721114 14394959 = (813679, 20184115) := by decide +kernel
private theorem upper3101ProjectionD11Device18_left_4 : pluckerChunk 96 27 27 10 123 2 14 cML_upper3101ProjectionD11Device18_left rIL_upper3101ProjectionD11Device18_left 198 26 20 813679 20184115 = (819195, 20639793) := by decide +kernel
private theorem upper3101ProjectionD11Device18_left_5 : pluckerChunk 96 27 27 10 123 2 14 cML_upper3101ProjectionD11Device18_left rIL_upper3101ProjectionD11Device18_left 198 20 0 819195 20639793 = (819195, 20639793) := by decide +kernel
private theorem upper3101ProjectionD11Device18_left : pluckerUGFast 96 27 27 10 123 2 = (819195, 20639793) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device18_left root_upper3101ProjectionD11Device18_left cm_upper3101ProjectionD11Device18_left rl_upper3101ProjectionD11Device18_left
  rw [show 27 + 123 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device18_left_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device18_left_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device18_left_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device18_left_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device18_left_4]
  exact upper3101ProjectionD11Device18_left_5
theorem upper3101ProjectionD11Device18_ok : proved 3101 3200 upper3101ProjectionD11Device18 := by
  change skewCheck 3101 3200 179 2 ⟨70,96,27,27,10,18,443⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device18_count upper3101ProjectionD11Device18_rank upper3101ProjectionD11Device18_left upper3101ProjectionD11Device18_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper3101ProjectionD11Device19 : Device := ⟨⟨57,78,24,24,9,11,254⟩, 179, 2⟩
private theorem upper3101ProjectionD11Device19_count : triStatsFast 78 24 24 9 = (10720, 480040, 161105) := by decide +kernel
private theorem upper3101ProjectionD11Device19_rank_0 : triRankChunk 57 24 24 9 70 9 0 = 170796 := by decide +kernel
private theorem upper3101ProjectionD11Device19_rank_1 : triRankChunk 57 24 24 9 9 0 170796 = 179211 := by decide +kernel
private theorem upper3101ProjectionD11Device19_rank : triRankFastB 57 78 24 24 9 = 179211 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device19_rank_0]
  exact upper3101ProjectionD11Device19_rank_1
private def cML_upper3101ProjectionD11Device19_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_upper3101ProjectionD11Device19_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144]
private theorem cMF_upper3101ProjectionD11Device19_right : cFastB 24 24 9 102 24 24 = 160 := by decide +kernel
private theorem root_upper3101ProjectionD11Device19_right : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device19_right : buildCMid 24 24 9 102 (nmin (78 + 1) 24) 0 = cML_upper3101ProjectionD11Device19_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device19_right : buildRInf 11 160 200 1 = rIL_upper3101ProjectionD11Device19_right := by decide +kernel
private theorem upper3101ProjectionD11Device19_right_0 : pluckerChunk 78 24 24 9 102 11 12 cML_upper3101ProjectionD11Device19_right rIL_upper3101ProjectionD11Device19_right 160 26 100 0 0 = (94041, 1319579) := by decide +kernel
private theorem upper3101ProjectionD11Device19_right_1 : pluckerChunk 78 24 24 9 102 11 12 cML_upper3101ProjectionD11Device19_right rIL_upper3101ProjectionD11Device19_right 160 26 74 94041 1319579 = (251107, 5714281) := by decide +kernel
private theorem upper3101ProjectionD11Device19_right_2 : pluckerChunk 78 24 24 9 102 11 12 cML_upper3101ProjectionD11Device19_right rIL_upper3101ProjectionD11Device19_right 160 26 48 251107 5714281 = (300928, 8274813) := by decide +kernel
private theorem upper3101ProjectionD11Device19_right_3 : pluckerChunk 78 24 24 9 102 11 12 cML_upper3101ProjectionD11Device19_right rIL_upper3101ProjectionD11Device19_right 160 26 22 300928 8274813 = (301096, 8287118) := by decide +kernel
private theorem upper3101ProjectionD11Device19_right_4 : pluckerChunk 78 24 24 9 102 11 12 cML_upper3101ProjectionD11Device19_right rIL_upper3101ProjectionD11Device19_right 160 22 0 301096 8287118 = (301096, 8287118) := by decide +kernel
private theorem upper3101ProjectionD11Device19_right : pluckerUGFast 78 24 24 9 102 11 = (301096, 8287118) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device19_right root_upper3101ProjectionD11Device19_right cm_upper3101ProjectionD11Device19_right rl_upper3101ProjectionD11Device19_right
  rw [show 24 + 102 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device19_right_0]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device19_right_1]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device19_right_2]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device19_right_3]
  exact upper3101ProjectionD11Device19_right_4
private def cML_upper3101ProjectionD11Device19_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_upper3101ProjectionD11Device19_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147]
private theorem cMF_upper3101ProjectionD11Device19_left : cFastB 24 24 9 102 24 24 = 160 := by decide +kernel
private theorem root_upper3101ProjectionD11Device19_left : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device19_left : buildCMid 24 24 9 102 (nmin (78 + 1) 24) 0 = cML_upper3101ProjectionD11Device19_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device19_left : buildRInf 2 160 200 1 = rIL_upper3101ProjectionD11Device19_left := by decide +kernel
private theorem upper3101ProjectionD11Device19_left_0 : pluckerChunk 78 24 24 9 102 2 12 cML_upper3101ProjectionD11Device19_left rIL_upper3101ProjectionD11Device19_left 160 26 100 0 0 = (109295, 543882) := by decide +kernel
private theorem upper3101ProjectionD11Device19_left_1 : pluckerChunk 78 24 24 9 102 2 12 cML_upper3101ProjectionD11Device19_left rIL_upper3101ProjectionD11Device19_left 160 26 74 109295 543882 = (315698, 3940766) := by decide +kernel
private theorem upper3101ProjectionD11Device19_left_2 : pluckerChunk 78 24 24 9 102 2 12 cML_upper3101ProjectionD11Device19_left rIL_upper3101ProjectionD11Device19_left 160 26 48 315698 3940766 = (415903, 8007326) := by decide +kernel
private theorem upper3101ProjectionD11Device19_left_3 : pluckerChunk 78 24 24 9 102 2 12 cML_upper3101ProjectionD11Device19_left rIL_upper3101ProjectionD11Device19_left 160 26 22 415903 8007326 = (428038, 8747934) := by decide +kernel
private theorem upper3101ProjectionD11Device19_left_4 : pluckerChunk 78 24 24 9 102 2 12 cML_upper3101ProjectionD11Device19_left rIL_upper3101ProjectionD11Device19_left 160 22 0 428038 8747934 = (428038, 8747934) := by decide +kernel
private theorem upper3101ProjectionD11Device19_left : pluckerUGFast 78 24 24 9 102 2 = (428038, 8747934) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device19_left root_upper3101ProjectionD11Device19_left cm_upper3101ProjectionD11Device19_left rl_upper3101ProjectionD11Device19_left
  rw [show 24 + 102 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device19_left_0]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device19_left_1]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device19_left_2]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device19_left_3]
  exact upper3101ProjectionD11Device19_left_4
theorem upper3101ProjectionD11Device19_ok : proved 3101 3200 upper3101ProjectionD11Device19 := by
  change skewCheck 3101 3200 179 2 ⟨57,78,24,24,9,11,254⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device19_count upper3101ProjectionD11Device19_rank upper3101ProjectionD11Device19_left upper3101ProjectionD11Device19_right (by decide +kernel)

def upper3101ProjectionD11Device20 : Device := ⟨⟨60,82,25,25,10,8,104⟩, 179, 2⟩
private theorem upper3101ProjectionD11Device20_count : triStatsFast 82 25 25 10 = (12408, 583528, 196130) := by decide +kernel
private theorem upper3101ProjectionD11Device20_rank_0 : triRankChunk 60 25 25 10 70 13 0 = 195774 := by decide +kernel
private theorem upper3101ProjectionD11Device20_rank_1 : triRankChunk 60 25 25 10 13 0 195774 = 218786 := by decide +kernel
private theorem upper3101ProjectionD11Device20_rank : triRankFastB 60 82 25 25 10 = 218786 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device20_rank_0]
  exact upper3101ProjectionD11Device20_rank_1
private def cML_upper3101ProjectionD11Device20_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_upper3101ProjectionD11Device20_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_upper3101ProjectionD11Device20_right : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_upper3101ProjectionD11Device20_right : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device20_right : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_upper3101ProjectionD11Device20_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device20_right : buildRInf 8 176 200 1 = rIL_upper3101ProjectionD11Device20_right := by decide +kernel
private theorem upper3101ProjectionD11Device20_right_0 : pluckerChunk 82 25 25 10 107 8 13 cML_upper3101ProjectionD11Device20_right rIL_upper3101ProjectionD11Device20_right 176 26 106 0 0 = (107847, 1175724) := by decide +kernel
private theorem upper3101ProjectionD11Device20_right_1 : pluckerChunk 82 25 25 10 107 8 13 cML_upper3101ProjectionD11Device20_right rIL_upper3101ProjectionD11Device20_right 176 26 80 107847 1175724 = (316372, 6153765) := by decide +kernel
private theorem upper3101ProjectionD11Device20_right_2 : pluckerChunk 82 25 25 10 107 8 13 cML_upper3101ProjectionD11Device20_right rIL_upper3101ProjectionD11Device20_right 176 26 54 316372 6153765 = (406036, 10495259) := by decide +kernel
private theorem upper3101ProjectionD11Device20_right_3 : pluckerChunk 82 25 25 10 107 8 13 cML_upper3101ProjectionD11Device20_right rIL_upper3101ProjectionD11Device20_right 176 26 28 406036 10495259 = (411238, 10853086) := by decide +kernel
private theorem upper3101ProjectionD11Device20_right_4 : pluckerChunk 82 25 25 10 107 8 13 cML_upper3101ProjectionD11Device20_right rIL_upper3101ProjectionD11Device20_right 176 26 2 411238 10853086 = (411238, 10853086) := by decide +kernel
private theorem upper3101ProjectionD11Device20_right_5 : pluckerChunk 82 25 25 10 107 8 13 cML_upper3101ProjectionD11Device20_right rIL_upper3101ProjectionD11Device20_right 176 2 0 411238 10853086 = (411238, 10853086) := by decide +kernel
private theorem upper3101ProjectionD11Device20_right : pluckerUGFast 82 25 25 10 107 8 = (411238, 10853086) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device20_right root_upper3101ProjectionD11Device20_right cm_upper3101ProjectionD11Device20_right rl_upper3101ProjectionD11Device20_right
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device20_right_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device20_right_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device20_right_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device20_right_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device20_right_4]
  exact upper3101ProjectionD11Device20_right_5
private def cML_upper3101ProjectionD11Device20_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_upper3101ProjectionD11Device20_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem cMF_upper3101ProjectionD11Device20_left : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_upper3101ProjectionD11Device20_left : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device20_left : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_upper3101ProjectionD11Device20_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device20_left : buildRInf 2 176 200 1 = rIL_upper3101ProjectionD11Device20_left := by decide +kernel
private theorem upper3101ProjectionD11Device20_left_0 : pluckerChunk 82 25 25 10 107 2 13 cML_upper3101ProjectionD11Device20_left rIL_upper3101ProjectionD11Device20_left 176 26 106 0 0 = (118155, 577864) := by decide +kernel
private theorem upper3101ProjectionD11Device20_left_1 : pluckerChunk 82 25 25 10 107 2 13 cML_upper3101ProjectionD11Device20_left rIL_upper3101ProjectionD11Device20_left 176 26 80 118155 577864 = (366140, 4423998) := by decide +kernel
private theorem upper3101ProjectionD11Device20_left_2 : pluckerChunk 82 25 25 10 107 2 13 cML_upper3101ProjectionD11Device20_left rIL_upper3101ProjectionD11Device20_left 176 26 54 366140 4423998 = (498246, 9663128) := by decide +kernel
private theorem upper3101ProjectionD11Device20_left_3 : pluckerChunk 82 25 25 10 107 2 13 cML_upper3101ProjectionD11Device20_left rIL_upper3101ProjectionD11Device20_left 176 26 28 498246 9663128 = (523246, 11189361) := by decide +kernel
private theorem upper3101ProjectionD11Device20_left_4 : pluckerChunk 82 25 25 10 107 2 13 cML_upper3101ProjectionD11Device20_left rIL_upper3101ProjectionD11Device20_left 176 26 2 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem upper3101ProjectionD11Device20_left_5 : pluckerChunk 82 25 25 10 107 2 13 cML_upper3101ProjectionD11Device20_left rIL_upper3101ProjectionD11Device20_left 176 2 0 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem upper3101ProjectionD11Device20_left : pluckerUGFast 82 25 25 10 107 2 = (523246, 11189361) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device20_left root_upper3101ProjectionD11Device20_left cm_upper3101ProjectionD11Device20_left rl_upper3101ProjectionD11Device20_left
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device20_left_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device20_left_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device20_left_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device20_left_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device20_left_4]
  exact upper3101ProjectionD11Device20_left_5
theorem upper3101ProjectionD11Device20_ok : proved 3101 3200 upper3101ProjectionD11Device20 := by
  change skewCheck 3101 3200 179 2 ⟨60,82,25,25,10,8,104⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device20_count upper3101ProjectionD11Device20_rank upper3101ProjectionD11Device20_left upper3101ProjectionD11Device20_right (by decide +kernel)

def upper3101ProjectionD11Device21 : Device := ⟨⟨77,105,31,31,12,21,173⟩, 269, 2⟩
private theorem upper3101ProjectionD11Device21_count : triStatsFast 105 31 31 12 = (23530, 1411540, 460668) := by decide +kernel
private theorem upper3101ProjectionD11Device21_rank_0 : triRankChunk 77 31 31 12 70 36 0 = 253340 := by decide +kernel
private theorem upper3101ProjectionD11Device21_rank_1 : triRankChunk 77 31 31 12 36 0 253340 = 535310 := by decide +kernel
private theorem upper3101ProjectionD11Device21_rank : triRankFastB 77 105 31 31 12 = 535310 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 70 + 36 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device21_rank_0]
  exact upper3101ProjectionD11Device21_rank_1
private def cML_upper3101ProjectionD11Device21_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_upper3101ProjectionD11Device21_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem cMF_upper3101ProjectionD11Device21_right : cFastB 31 31 12 136 31 31 = 260 := by decide +kernel
private theorem root_upper3101ProjectionD11Device21_right : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device21_right : buildCMid 31 31 12 136 (nmin (105 + 1) 31) 0 = cML_upper3101ProjectionD11Device21_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device21_right : buildRInf 21 260 200 1 = rIL_upper3101ProjectionD11Device21_right := by decide +kernel
private theorem upper3101ProjectionD11Device21_right_0 : pluckerChunk 105 31 31 12 136 21 16 cML_upper3101ProjectionD11Device21_right rIL_upper3101ProjectionD11Device21_right 260 26 141 0 0 = (125993, 3005218) := by decide +kernel
private theorem upper3101ProjectionD11Device21_right_1 : pluckerChunk 105 31 31 12 136 21 16 cML_upper3101ProjectionD11Device21_right rIL_upper3101ProjectionD11Device21_right 260 26 115 125993 3005218 = (499771, 15410599) := by decide +kernel
private theorem upper3101ProjectionD11Device21_right_2 : pluckerChunk 105 31 31 12 136 21 16 cML_upper3101ProjectionD11Device21_right rIL_upper3101ProjectionD11Device21_right 260 26 89 499771 15410599 = (712087, 27669755) := by decide +kernel
private theorem upper3101ProjectionD11Device21_right_3 : pluckerChunk 105 31 31 12 136 21 16 cML_upper3101ProjectionD11Device21_right rIL_upper3101ProjectionD11Device21_right 260 26 63 712087 27669755 = (758632, 31403293) := by decide +kernel
private theorem upper3101ProjectionD11Device21_right_4 : pluckerChunk 105 31 31 12 136 21 16 cML_upper3101ProjectionD11Device21_right rIL_upper3101ProjectionD11Device21_right 260 26 37 758632 31403293 = (758632, 31403293) := by decide +kernel
private theorem upper3101ProjectionD11Device21_right_5 : pluckerChunk 105 31 31 12 136 21 16 cML_upper3101ProjectionD11Device21_right rIL_upper3101ProjectionD11Device21_right 260 26 11 758632 31403293 = (758632, 31403293) := by decide +kernel
private theorem upper3101ProjectionD11Device21_right_6 : pluckerChunk 105 31 31 12 136 21 16 cML_upper3101ProjectionD11Device21_right rIL_upper3101ProjectionD11Device21_right 260 11 0 758632 31403293 = (758632, 31403293) := by decide +kernel
private theorem upper3101ProjectionD11Device21_right : pluckerUGFast 105 31 31 12 136 21 = (758632, 31403293) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device21_right root_upper3101ProjectionD11Device21_right cm_upper3101ProjectionD11Device21_right rl_upper3101ProjectionD11Device21_right
  rw [show 31 + 136 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device21_right_0]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device21_right_1]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device21_right_2]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device21_right_3]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device21_right_4]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device21_right_5]
  exact upper3101ProjectionD11Device21_right_6
private def cML_upper3101ProjectionD11Device21_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_upper3101ProjectionD11Device21_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247]
private theorem cMF_upper3101ProjectionD11Device21_left : cFastB 31 31 12 136 31 31 = 260 := by decide +kernel
private theorem root_upper3101ProjectionD11Device21_left : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device21_left : buildCMid 31 31 12 136 (nmin (105 + 1) 31) 0 = cML_upper3101ProjectionD11Device21_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device21_left : buildRInf 2 260 200 1 = rIL_upper3101ProjectionD11Device21_left := by decide +kernel
private theorem upper3101ProjectionD11Device21_left_0 : pluckerChunk 105 31 31 12 136 2 16 cML_upper3101ProjectionD11Device21_left rIL_upper3101ProjectionD11Device21_left 260 26 141 0 0 = (158844, 769488) := by decide +kernel
private theorem upper3101ProjectionD11Device21_left_1 : pluckerChunk 105 31 31 12 136 2 16 cML_upper3101ProjectionD11Device21_left rIL_upper3101ProjectionD11Device21_left 260 26 115 158844 769488 = (675489, 6860628) := by decide +kernel
private theorem upper3101ProjectionD11Device21_left_2 : pluckerChunk 105 31 31 12 136 2 16 cML_upper3101ProjectionD11Device21_left rIL_upper3101ProjectionD11Device21_left 260 26 89 675489 6860628 = (1050628, 19601435) := by decide +kernel
private theorem upper3101ProjectionD11Device21_left_3 : pluckerChunk 105 31 31 12 136 2 16 cML_upper3101ProjectionD11Device21_left rIL_upper3101ProjectionD11Device21_left 260 26 63 1050628 19601435 = (1250022, 31373403) := by decide +kernel
private theorem upper3101ProjectionD11Device21_left_4 : pluckerChunk 105 31 31 12 136 2 16 cML_upper3101ProjectionD11Device21_left rIL_upper3101ProjectionD11Device21_left 260 26 37 1250022 31373403 = (1291921, 34768914) := by decide +kernel
private theorem upper3101ProjectionD11Device21_left_5 : pluckerChunk 105 31 31 12 136 2 16 cML_upper3101ProjectionD11Device21_left rIL_upper3101ProjectionD11Device21_left 260 26 11 1291921 34768914 = (1291921, 34768914) := by decide +kernel
private theorem upper3101ProjectionD11Device21_left_6 : pluckerChunk 105 31 31 12 136 2 16 cML_upper3101ProjectionD11Device21_left rIL_upper3101ProjectionD11Device21_left 260 11 0 1291921 34768914 = (1291921, 34768914) := by decide +kernel
private theorem upper3101ProjectionD11Device21_left : pluckerUGFast 105 31 31 12 136 2 = (1291921, 34768914) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device21_left root_upper3101ProjectionD11Device21_left cm_upper3101ProjectionD11Device21_left rl_upper3101ProjectionD11Device21_left
  rw [show 31 + 136 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device21_left_0]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device21_left_1]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device21_left_2]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device21_left_3]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device21_left_4]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device21_left_5]
  exact upper3101ProjectionD11Device21_left_6
theorem upper3101ProjectionD11Device21_ok : proved 3101 3200 upper3101ProjectionD11Device21 := by
  change skewCheck 3101 3200 269 2 ⟨77,105,31,31,12,21,173⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device21_count upper3101ProjectionD11Device21_rank upper3101ProjectionD11Device21_left upper3101ProjectionD11Device21_right (by decide +kernel)

def upper3101ProjectionD11Device22 : Device := ⟨⟨90,124,33,33,13,20,461⟩, 25000000, 13⟩
private theorem upper3101ProjectionD11Device22_count : triStatsFast 124 33 33 13 = (31899, 2233126, 668752) := by decide +kernel
private theorem upper3101ProjectionD11Device22_rank_0 : triRankChunk 90 33 33 13 70 55 0 = 222705 := by decide +kernel
private theorem upper3101ProjectionD11Device22_rank_1 : triRankChunk 90 33 33 13 55 0 222705 = 850199 := by decide +kernel
private theorem upper3101ProjectionD11Device22_rank : triRankFastB 90 124 33 33 13 = 850199 := by
  apply triRankFastB_of_chunk
  rw [show 124 + 1 = 70 + 55 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device22_rank_0]
  exact upper3101ProjectionD11Device22_rank_1
private def cML_upper3101ProjectionD11Device22_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 216, 228, 239, 249, 258, 266, 273, 279, 284, 288, 291, 293]
private def rIL_upper3101ProjectionD11Device22_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_upper3101ProjectionD11Device22_right : cFastB 33 33 13 157 33 33 = 294 := by decide +kernel
private theorem root_upper3101ProjectionD11Device22_right : Nat.sqrt 294 = 17 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device22_right : buildCMid 33 33 13 157 (nmin (124 + 1) 33) 0 = cML_upper3101ProjectionD11Device22_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device22_right : buildRInf 20 294 200 1 = rIL_upper3101ProjectionD11Device22_right := by decide +kernel
private theorem upper3101ProjectionD11Device22_right_0 : pluckerChunk 124 33 33 13 157 20 17 cML_upper3101ProjectionD11Device22_right rIL_upper3101ProjectionD11Device22_right 294 26 164 0 0 = (160573, 3668125) := by decide +kernel
private theorem upper3101ProjectionD11Device22_right_1 : pluckerChunk 124 33 33 13 157 20 17 cML_upper3101ProjectionD11Device22_right rIL_upper3101ProjectionD11Device22_right 294 26 138 160573 3668125 = (721591, 21171384) := by decide +kernel
private theorem upper3101ProjectionD11Device22_right_2 : pluckerChunk 124 33 33 13 157 20 17 cML_upper3101ProjectionD11Device22_right rIL_upper3101ProjectionD11Device22_right 294 26 112 721591 21171384 = (1120535, 43323683) := by decide +kernel
private theorem upper3101ProjectionD11Device22_right_3 : pluckerChunk 124 33 33 13 157 20 17 cML_upper3101ProjectionD11Device22_right rIL_upper3101ProjectionD11Device22_right 294 26 86 1120535 43323683 = (1320735, 59489996) := by decide +kernel
private theorem upper3101ProjectionD11Device22_right_4 : pluckerChunk 124 33 33 13 157 20 17 cML_upper3101ProjectionD11Device22_right rIL_upper3101ProjectionD11Device22_right 294 26 60 1320735 59489996 = (1349495, 62439441) := by decide +kernel
private theorem upper3101ProjectionD11Device22_right_5 : pluckerChunk 124 33 33 13 157 20 17 cML_upper3101ProjectionD11Device22_right rIL_upper3101ProjectionD11Device22_right 294 26 34 1349495 62439441 = (1349495, 62439441) := by decide +kernel
private theorem upper3101ProjectionD11Device22_right_6 : pluckerChunk 124 33 33 13 157 20 17 cML_upper3101ProjectionD11Device22_right rIL_upper3101ProjectionD11Device22_right 294 26 8 1349495 62439441 = (1349495, 62439441) := by decide +kernel
private theorem upper3101ProjectionD11Device22_right_7 : pluckerChunk 124 33 33 13 157 20 17 cML_upper3101ProjectionD11Device22_right rIL_upper3101ProjectionD11Device22_right 294 8 0 1349495 62439441 = (1349495, 62439441) := by decide +kernel
private theorem upper3101ProjectionD11Device22_right : pluckerUGFast 124 33 33 13 157 20 = (1349495, 62439441) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device22_right root_upper3101ProjectionD11Device22_right cm_upper3101ProjectionD11Device22_right rl_upper3101ProjectionD11Device22_right
  rw [show 33 + 157 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device22_right_0]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device22_right_1]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device22_right_2]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device22_right_3]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device22_right_4]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device22_right_5]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device22_right_6]
  exact upper3101ProjectionD11Device22_right_7
private def cML_upper3101ProjectionD11Device22_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 216, 228, 239, 249, 258, 266, 273, 279, 284, 288, 291, 293]
private def rIL_upper3101ProjectionD11Device22_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279]
private theorem cMF_upper3101ProjectionD11Device22_left : cFastB 33 33 13 157 33 33 = 294 := by decide +kernel
private theorem root_upper3101ProjectionD11Device22_left : Nat.sqrt 294 = 17 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device22_left : buildCMid 33 33 13 157 (nmin (124 + 1) 33) 0 = cML_upper3101ProjectionD11Device22_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device22_left : buildRInf 13 294 200 1 = rIL_upper3101ProjectionD11Device22_left := by decide +kernel
private theorem upper3101ProjectionD11Device22_left_0 : pluckerChunk 124 33 33 13 157 13 17 cML_upper3101ProjectionD11Device22_left rIL_upper3101ProjectionD11Device22_left 294 26 164 0 0 = (172676, 2735508) := by decide +kernel
private theorem upper3101ProjectionD11Device22_left_1 : pluckerChunk 124 33 33 13 157 13 17 cML_upper3101ProjectionD11Device22_left rIL_upper3101ProjectionD11Device22_left 294 26 138 172676 2735508 = (785304, 17509447) := by decide +kernel
private theorem upper3101ProjectionD11Device22_left_2 : pluckerChunk 124 33 33 13 157 13 17 cML_upper3101ProjectionD11Device22_left rIL_upper3101ProjectionD11Device22_left 294 26 112 785304 17509447 = (1239056, 39487312) := by decide +kernel
private theorem upper3101ProjectionD11Device22_left_3 : pluckerChunk 124 33 33 13 157 13 17 cML_upper3101ProjectionD11Device22_left rIL_upper3101ProjectionD11Device22_left 294 26 86 1239056 39487312 = (1494064, 58329213) := by decide +kernel
private theorem upper3101ProjectionD11Device22_left_4 : pluckerChunk 124 33 33 13 157 13 17 cML_upper3101ProjectionD11Device22_left rIL_upper3101ProjectionD11Device22_left 294 26 60 1494064 58329213 = (1558438, 64568327) := by decide +kernel
private theorem upper3101ProjectionD11Device22_left_5 : pluckerChunk 124 33 33 13 157 13 17 cML_upper3101ProjectionD11Device22_left rIL_upper3101ProjectionD11Device22_left 294 26 34 1558438 64568327 = (1558453, 64570157) := by decide +kernel
private theorem upper3101ProjectionD11Device22_left_6 : pluckerChunk 124 33 33 13 157 13 17 cML_upper3101ProjectionD11Device22_left rIL_upper3101ProjectionD11Device22_left 294 26 8 1558453 64570157 = (1558453, 64570157) := by decide +kernel
private theorem upper3101ProjectionD11Device22_left_7 : pluckerChunk 124 33 33 13 157 13 17 cML_upper3101ProjectionD11Device22_left rIL_upper3101ProjectionD11Device22_left 294 8 0 1558453 64570157 = (1558453, 64570157) := by decide +kernel
private theorem upper3101ProjectionD11Device22_left : pluckerUGFast 124 33 33 13 157 13 = (1558453, 64570157) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device22_left root_upper3101ProjectionD11Device22_left cm_upper3101ProjectionD11Device22_left rl_upper3101ProjectionD11Device22_left
  rw [show 33 + 157 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device22_left_0]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device22_left_1]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device22_left_2]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device22_left_3]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device22_left_4]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device22_left_5]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device22_left_6]
  exact upper3101ProjectionD11Device22_left_7
theorem upper3101ProjectionD11Device22_ok : proved 3101 3200 upper3101ProjectionD11Device22 := by
  change skewCheck 3101 3200 25000000 13 ⟨90,124,33,33,13,20,461⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device22_count upper3101ProjectionD11Device22_rank upper3101ProjectionD11Device22_left upper3101ProjectionD11Device22_right (by decide +kernel)

def upper3101ProjectionD11Device23 : Device := ⟨⟨68,93,27,27,10,13,124⟩, 179, 1⟩
private theorem upper3101ProjectionD11Device23_count : triStatsFast 93 27 27 10 = (15939, 845097, 269852) := by decide +kernel
private theorem upper3101ProjectionD11Device23_rank_0 : triRankChunk 68 27 27 10 70 24 0 = 212953 := by decide +kernel
private theorem upper3101ProjectionD11Device23_rank_1 : triRankChunk 68 27 27 10 24 0 212953 = 320473 := by decide +kernel
private theorem upper3101ProjectionD11Device23_rank : triRankFastB 68 93 27 27 10 = 320473 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device23_rank_0]
  exact upper3101ProjectionD11Device23_rank_1
private def cML_upper3101ProjectionD11Device23_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_upper3101ProjectionD11Device23_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189]
private theorem cMF_upper3101ProjectionD11Device23_right : cFastB 27 27 10 120 27 27 = 198 := by decide +kernel
private theorem root_upper3101ProjectionD11Device23_right : Nat.sqrt 198 = 14 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device23_right : buildCMid 27 27 10 120 (nmin (93 + 1) 27) 0 = cML_upper3101ProjectionD11Device23_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device23_right : buildRInf 13 198 200 1 = rIL_upper3101ProjectionD11Device23_right := by decide +kernel
private theorem upper3101ProjectionD11Device23_right_0 : pluckerChunk 93 27 27 10 120 13 14 cML_upper3101ProjectionD11Device23_right rIL_upper3101ProjectionD11Device23_right 198 26 121 0 0 = (118143, 1878225) := by decide +kernel
private theorem upper3101ProjectionD11Device23_right_1 : pluckerChunk 93 27 27 10 120 13 14 cML_upper3101ProjectionD11Device23_right rIL_upper3101ProjectionD11Device23_right 198 26 95 118143 1878225 = (384281, 9289134) := by decide +kernel
private theorem upper3101ProjectionD11Device23_right_2 : pluckerChunk 93 27 27 10 120 13 14 cML_upper3101ProjectionD11Device23_right rIL_upper3101ProjectionD11Device23_right 198 26 69 384281 9289134 = (517323, 16327191) := by decide +kernel
private theorem upper3101ProjectionD11Device23_right_3 : pluckerChunk 93 27 27 10 120 13 14 cML_upper3101ProjectionD11Device23_right rIL_upper3101ProjectionD11Device23_right 198 26 43 517323 16327191 = (535116, 17645046) := by decide +kernel
private theorem upper3101ProjectionD11Device23_right_4 : pluckerChunk 93 27 27 10 120 13 14 cML_upper3101ProjectionD11Device23_right rIL_upper3101ProjectionD11Device23_right 198 26 17 535116 17645046 = (535116, 17645046) := by decide +kernel
private theorem upper3101ProjectionD11Device23_right_5 : pluckerChunk 93 27 27 10 120 13 14 cML_upper3101ProjectionD11Device23_right rIL_upper3101ProjectionD11Device23_right 198 17 0 535116 17645046 = (535116, 17645046) := by decide +kernel
private theorem upper3101ProjectionD11Device23_right : pluckerUGFast 93 27 27 10 120 13 = (535116, 17645046) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device23_right root_upper3101ProjectionD11Device23_right cm_upper3101ProjectionD11Device23_right rl_upper3101ProjectionD11Device23_right
  rw [show 27 + 120 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device23_right_0]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device23_right_1]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device23_right_2]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device23_right_3]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device23_right_4]
  exact upper3101ProjectionD11Device23_right_5
private def cML_upper3101ProjectionD11Device23_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_upper3101ProjectionD11Device23_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193]
private theorem cMF_upper3101ProjectionD11Device23_left : cFastB 27 27 10 120 27 27 = 198 := by decide +kernel
private theorem root_upper3101ProjectionD11Device23_left : Nat.sqrt 198 = 14 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device23_left : buildCMid 27 27 10 120 (nmin (93 + 1) 27) 0 = cML_upper3101ProjectionD11Device23_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device23_left : buildRInf 1 198 200 1 = rIL_upper3101ProjectionD11Device23_left := by decide +kernel
private theorem upper3101ProjectionD11Device23_left_0 : pluckerChunk 93 27 27 10 120 1 14 cML_upper3101ProjectionD11Device23_left rIL_upper3101ProjectionD11Device23_left 198 26 121 0 0 = (138760, 537980) := by decide +kernel
private theorem upper3101ProjectionD11Device23_left_1 : pluckerChunk 93 27 27 10 120 1 14 cML_upper3101ProjectionD11Device23_left rIL_upper3101ProjectionD11Device23_left 198 26 95 138760 537980 = (485548, 4889701) := by decide +kernel
private theorem upper3101ProjectionD11Device23_left_2 : pluckerChunk 93 27 27 10 120 1 14 cML_upper3101ProjectionD11Device23_left rIL_upper3101ProjectionD11Device23_left 198 26 69 485548 4889701 = (707796, 12885026) := by decide +kernel
private theorem upper3101ProjectionD11Device23_left_3 : pluckerChunk 93 27 27 10 120 1 14 cML_upper3101ProjectionD11Device23_left rIL_upper3101ProjectionD11Device23_left 198 26 43 707796 12885026 = (796997, 18242519) := by decide +kernel
private theorem upper3101ProjectionD11Device23_left_4 : pluckerChunk 93 27 27 10 120 1 14 cML_upper3101ProjectionD11Device23_left rIL_upper3101ProjectionD11Device23_left 198 26 17 796997 18242519 = (801967, 18640133) := by decide +kernel
private theorem upper3101ProjectionD11Device23_left_5 : pluckerChunk 93 27 27 10 120 1 14 cML_upper3101ProjectionD11Device23_left rIL_upper3101ProjectionD11Device23_left 198 17 0 801967 18640133 = (801967, 18640133) := by decide +kernel
private theorem upper3101ProjectionD11Device23_left : pluckerUGFast 93 27 27 10 120 1 = (801967, 18640133) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device23_left root_upper3101ProjectionD11Device23_left cm_upper3101ProjectionD11Device23_left rl_upper3101ProjectionD11Device23_left
  rw [show 27 + 120 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device23_left_0]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device23_left_1]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device23_left_2]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device23_left_3]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device23_left_4]
  exact upper3101ProjectionD11Device23_left_5
theorem upper3101ProjectionD11Device23_ok : proved 3101 3200 upper3101ProjectionD11Device23 := by
  change skewCheck 3101 3200 179 1 ⟨68,93,27,27,10,13,124⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device23_count upper3101ProjectionD11Device23_rank upper3101ProjectionD11Device23_left upper3101ProjectionD11Device23_right (by decide +kernel)

def upper3101ProjectionD11Device24 : Device := ⟨⟨42,57,17,17,7,2,67⟩, 179, 1⟩
private theorem upper3101ProjectionD11Device24_count : triStatsFast 57 17 17 7 = (4356, 141988, 46772) := by decide +kernel
private theorem upper3101ProjectionD11Device24_rank_0 : triRankChunk 42 17 17 7 58 0 0 = 54795 := by decide +kernel
private theorem upper3101ProjectionD11Device24_rank : triRankFastB 42 57 17 17 7 = 54795 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device24_rank_0
private def cML_upper3101ProjectionD11Device24_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_upper3101ProjectionD11Device24_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem cMF_upper3101ProjectionD11Device24_right : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem root_upper3101ProjectionD11Device24_right : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device24_right : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_upper3101ProjectionD11Device24_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device24_right : buildRInf 2 88 200 1 = rIL_upper3101ProjectionD11Device24_right := by decide +kernel
private theorem upper3101ProjectionD11Device24_right_0 : pluckerChunk 57 17 17 7 74 2 9 cML_upper3101ProjectionD11Device24_right rIL_upper3101ProjectionD11Device24_right 88 26 65 0 0 = (58255, 356459) := by decide +kernel
private theorem upper3101ProjectionD11Device24_right_1 : pluckerChunk 57 17 17 7 74 2 9 cML_upper3101ProjectionD11Device24_right rIL_upper3101ProjectionD11Device24_right 88 26 39 58255 356459 = (115632, 1630143) := by decide +kernel
private theorem upper3101ProjectionD11Device24_right_2 : pluckerChunk 57 17 17 7 74 2 9 cML_upper3101ProjectionD11Device24_right rIL_upper3101ProjectionD11Device24_right 88 26 13 115632 1630143 = (122673, 1927450) := by decide +kernel
private theorem upper3101ProjectionD11Device24_right_3 : pluckerChunk 57 17 17 7 74 2 9 cML_upper3101ProjectionD11Device24_right rIL_upper3101ProjectionD11Device24_right 88 13 0 122673 1927450 = (122673, 1927450) := by decide +kernel
private theorem upper3101ProjectionD11Device24_right : pluckerUGFast 57 17 17 7 74 2 = (122673, 1927450) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device24_right root_upper3101ProjectionD11Device24_right cm_upper3101ProjectionD11Device24_right rl_upper3101ProjectionD11Device24_right
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device24_right_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device24_right_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device24_right_2]
  exact upper3101ProjectionD11Device24_right_3
private def cML_upper3101ProjectionD11Device24_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_upper3101ProjectionD11Device24_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_upper3101ProjectionD11Device24_left : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem root_upper3101ProjectionD11Device24_left : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device24_left : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_upper3101ProjectionD11Device24_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device24_left : buildRInf 1 88 200 1 = rIL_upper3101ProjectionD11Device24_left := by decide +kernel
private theorem upper3101ProjectionD11Device24_left_0 : pluckerChunk 57 17 17 7 74 1 9 cML_upper3101ProjectionD11Device24_left rIL_upper3101ProjectionD11Device24_left 88 26 65 0 0 = (59912, 293254) := by decide +kernel
private theorem upper3101ProjectionD11Device24_left_1 : pluckerChunk 57 17 17 7 74 1 9 cML_upper3101ProjectionD11Device24_left rIL_upper3101ProjectionD11Device24_left 88 26 39 59912 293254 = (121860, 1552566) := by decide +kernel
private theorem upper3101ProjectionD11Device24_left_2 : pluckerChunk 57 17 17 7 74 1 9 cML_upper3101ProjectionD11Device24_left rIL_upper3101ProjectionD11Device24_left 88 26 13 121860 1552566 = (131336, 1938424) := by decide +kernel
private theorem upper3101ProjectionD11Device24_left_3 : pluckerChunk 57 17 17 7 74 1 9 cML_upper3101ProjectionD11Device24_left rIL_upper3101ProjectionD11Device24_left 88 13 0 131336 1938424 = (131336, 1938424) := by decide +kernel
private theorem upper3101ProjectionD11Device24_left : pluckerUGFast 57 17 17 7 74 1 = (131336, 1938424) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device24_left root_upper3101ProjectionD11Device24_left cm_upper3101ProjectionD11Device24_left rl_upper3101ProjectionD11Device24_left
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device24_left_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device24_left_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device24_left_2]
  exact upper3101ProjectionD11Device24_left_3
theorem upper3101ProjectionD11Device24_ok : proved 3101 3200 upper3101ProjectionD11Device24 := by
  change skewCheck 3101 3200 179 1 ⟨42,57,17,17,7,2,67⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device24_count upper3101ProjectionD11Device24_rank upper3101ProjectionD11Device24_left upper3101ProjectionD11Device24_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper3101ProjectionD11Device25 : Device := ⟨⟨32,44,13,13,5,0,63⟩, 89, 0⟩
private theorem upper3101ProjectionD11Device25_count : triStatsFast 44 13 13 5 = (2079, 52236, 16846) := by decide +kernel
private theorem upper3101ProjectionD11Device25_rank_0 : triRankChunk 32 13 13 5 45 0 0 = 19749 := by decide +kernel
private theorem upper3101ProjectionD11Device25_rank : triRankFastB 32 44 13 13 5 = 19749 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device25_rank_0
private def cML_upper3101ProjectionD11Device25_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_upper3101ProjectionD11Device25_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_upper3101ProjectionD11Device25_right : cFastB 13 13 5 57 13 13 = 54 := by decide +kernel
private theorem root_upper3101ProjectionD11Device25_right : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device25_right : buildCMid 13 13 5 57 (nmin (44 + 1) 13) 0 = cML_upper3101ProjectionD11Device25_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device25_right : buildRInf 0 54 200 1 = rIL_upper3101ProjectionD11Device25_right := by decide +kernel
private theorem upper3101ProjectionD11Device25_right_0 : pluckerChunk 44 13 13 5 57 0 7 cML_upper3101ProjectionD11Device25_right rIL_upper3101ProjectionD11Device25_right 54 26 44 0 0 = (32443, 151891) := by decide +kernel
private theorem upper3101ProjectionD11Device25_right_1 : pluckerChunk 44 13 13 5 57 0 7 cML_upper3101ProjectionD11Device25_right rIL_upper3101ProjectionD11Device25_right 54 26 18 32443 151891 = (51995, 555050) := by decide +kernel
private theorem upper3101ProjectionD11Device25_right_2 : pluckerChunk 44 13 13 5 57 0 7 cML_upper3101ProjectionD11Device25_right rIL_upper3101ProjectionD11Device25_right 54 18 0 51995 555050 = (52199, 563045) := by decide +kernel
private theorem upper3101ProjectionD11Device25_right : pluckerUGFast 44 13 13 5 57 0 = (52199, 563045) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device25_right root_upper3101ProjectionD11Device25_right cm_upper3101ProjectionD11Device25_right rl_upper3101ProjectionD11Device25_right
  rw [show 13 + 57 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device25_right_0]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device25_right_1]
  exact upper3101ProjectionD11Device25_right_2
private def cML_upper3101ProjectionD11Device25_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_upper3101ProjectionD11Device25_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_upper3101ProjectionD11Device25_left : cFastB 13 13 5 57 13 13 = 54 := by decide +kernel
private theorem root_upper3101ProjectionD11Device25_left : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device25_left : buildCMid 13 13 5 57 (nmin (44 + 1) 13) 0 = cML_upper3101ProjectionD11Device25_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device25_left : buildRInf 0 54 200 1 = rIL_upper3101ProjectionD11Device25_left := by decide +kernel
private theorem upper3101ProjectionD11Device25_left_0 : pluckerChunk 44 13 13 5 57 0 7 cML_upper3101ProjectionD11Device25_left rIL_upper3101ProjectionD11Device25_left 54 26 44 0 0 = (32443, 151891) := by decide +kernel
private theorem upper3101ProjectionD11Device25_left_1 : pluckerChunk 44 13 13 5 57 0 7 cML_upper3101ProjectionD11Device25_left rIL_upper3101ProjectionD11Device25_left 54 26 18 32443 151891 = (51995, 555050) := by decide +kernel
private theorem upper3101ProjectionD11Device25_left_2 : pluckerChunk 44 13 13 5 57 0 7 cML_upper3101ProjectionD11Device25_left rIL_upper3101ProjectionD11Device25_left 54 18 0 51995 555050 = (52199, 563045) := by decide +kernel
private theorem upper3101ProjectionD11Device25_left : pluckerUGFast 44 13 13 5 57 0 = (52199, 563045) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device25_left root_upper3101ProjectionD11Device25_left cm_upper3101ProjectionD11Device25_left rl_upper3101ProjectionD11Device25_left
  rw [show 13 + 57 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device25_left_0]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device25_left_1]
  exact upper3101ProjectionD11Device25_left_2
theorem upper3101ProjectionD11Device25_ok : proved 3101 3200 upper3101ProjectionD11Device25 := by
  change skewCheck 3101 3200 89 0 ⟨32,44,13,13,5,0,63⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device25_count upper3101ProjectionD11Device25_rank upper3101ProjectionD11Device25_left upper3101ProjectionD11Device25_right (by decide +kernel)

def upper3101ProjectionD11Device26 : Device := ⟨⟨62,85,24,24,9,16,344⟩, 179, 1⟩
private theorem upper3101ProjectionD11Device26_count : triStatsFast 85 24 24 9 = (11840, 571880, 178430) := by decide +kernel
private theorem upper3101ProjectionD11Device26_rank_0 : triRankChunk 62 24 24 9 70 16 0 = 178905 := by decide +kernel
private theorem upper3101ProjectionD11Device26_rank_1 : triRankChunk 62 24 24 9 16 0 178905 = 217615 := by decide +kernel
private theorem upper3101ProjectionD11Device26_rank : triRankFastB 62 85 24 24 9 = 217615 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device26_rank_0]
  exact upper3101ProjectionD11Device26_rank_1
private def cML_upper3101ProjectionD11Device26_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_upper3101ProjectionD11Device26_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem cMF_upper3101ProjectionD11Device26_right : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem root_upper3101ProjectionD11Device26_right : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device26_right : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_upper3101ProjectionD11Device26_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device26_right : buildRInf 16 160 200 1 = rIL_upper3101ProjectionD11Device26_right := by decide +kernel
private theorem upper3101ProjectionD11Device26_right_0 : pluckerChunk 85 24 24 9 109 16 12 cML_upper3101ProjectionD11Device26_right rIL_upper3101ProjectionD11Device26_right 160 26 107 0 0 = (97407, 1853930) := by decide +kernel
private theorem upper3101ProjectionD11Device26_right_1 : pluckerChunk 85 24 24 9 109 16 12 cML_upper3101ProjectionD11Device26_right rIL_upper3101ProjectionD11Device26_right 160 26 81 97407 1853930 = (262689, 7319884) := by decide +kernel
private theorem upper3101ProjectionD11Device26_right_2 : pluckerChunk 85 24 24 9 109 16 12 cML_upper3101ProjectionD11Device26_right rIL_upper3101ProjectionD11Device26_right 160 26 55 262689 7319884 = (320221, 10592118) := by decide +kernel
private theorem upper3101ProjectionD11Device26_right_3 : pluckerChunk 85 24 24 9 109 16 12 cML_upper3101ProjectionD11Device26_right rIL_upper3101ProjectionD11Device26_right 160 26 29 320221 10592118 = (320797, 10637052) := by decide +kernel
private theorem upper3101ProjectionD11Device26_right_4 : pluckerChunk 85 24 24 9 109 16 12 cML_upper3101ProjectionD11Device26_right rIL_upper3101ProjectionD11Device26_right 160 26 3 320797 10637052 = (320797, 10637052) := by decide +kernel
private theorem upper3101ProjectionD11Device26_right_5 : pluckerChunk 85 24 24 9 109 16 12 cML_upper3101ProjectionD11Device26_right rIL_upper3101ProjectionD11Device26_right 160 3 0 320797 10637052 = (320797, 10637052) := by decide +kernel
private theorem upper3101ProjectionD11Device26_right : pluckerUGFast 85 24 24 9 109 16 = (320797, 10637052) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device26_right root_upper3101ProjectionD11Device26_right cm_upper3101ProjectionD11Device26_right rl_upper3101ProjectionD11Device26_right
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device26_right_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device26_right_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device26_right_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device26_right_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device26_right_4]
  exact upper3101ProjectionD11Device26_right_5
private def cML_upper3101ProjectionD11Device26_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_upper3101ProjectionD11Device26_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153]
private theorem cMF_upper3101ProjectionD11Device26_left : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem root_upper3101ProjectionD11Device26_left : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device26_left : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_upper3101ProjectionD11Device26_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device26_left : buildRInf 1 160 200 1 = rIL_upper3101ProjectionD11Device26_left := by decide +kernel
private theorem upper3101ProjectionD11Device26_left_0 : pluckerChunk 85 24 24 9 109 1 12 cML_upper3101ProjectionD11Device26_left rIL_upper3101ProjectionD11Device26_left 160 26 107 0 0 = (122816, 484900) := by decide +kernel
private theorem upper3101ProjectionD11Device26_left_1 : pluckerChunk 85 24 24 9 109 1 12 cML_upper3101ProjectionD11Device26_left rIL_upper3101ProjectionD11Device26_left 160 26 81 122816 484900 = (366380, 4070321) := by decide +kernel
private theorem upper3101ProjectionD11Device26_left_2 : pluckerChunk 85 24 24 9 109 1 12 cML_upper3101ProjectionD11Device26_left rIL_upper3101ProjectionD11Device26_left 160 26 55 366380 4070321 = (504986, 9467765) := by decide +kernel
private theorem upper3101ProjectionD11Device26_left_3 : pluckerChunk 85 24 24 9 109 1 12 cML_upper3101ProjectionD11Device26_left rIL_upper3101ProjectionD11Device26_left 160 26 29 504986 9467765 = (540587, 11649105) := by decide +kernel
private theorem upper3101ProjectionD11Device26_left_4 : pluckerChunk 85 24 24 9 109 1 12 cML_upper3101ProjectionD11Device26_left rIL_upper3101ProjectionD11Device26_left 160 26 3 540587 11649105 = (540620, 11651825) := by decide +kernel
private theorem upper3101ProjectionD11Device26_left_5 : pluckerChunk 85 24 24 9 109 1 12 cML_upper3101ProjectionD11Device26_left rIL_upper3101ProjectionD11Device26_left 160 3 0 540620 11651825 = (540620, 11651825) := by decide +kernel
private theorem upper3101ProjectionD11Device26_left : pluckerUGFast 85 24 24 9 109 1 = (540620, 11651825) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device26_left root_upper3101ProjectionD11Device26_left cm_upper3101ProjectionD11Device26_left rl_upper3101ProjectionD11Device26_left
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device26_left_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device26_left_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device26_left_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device26_left_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device26_left_4]
  exact upper3101ProjectionD11Device26_left_5
theorem upper3101ProjectionD11Device26_ok : proved 3101 3200 upper3101ProjectionD11Device26 := by
  change skewCheck 3101 3200 179 1 ⟨62,85,24,24,9,16,344⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device26_count upper3101ProjectionD11Device26_rank upper3101ProjectionD11Device26_left upper3101ProjectionD11Device26_right (by decide +kernel)

def upper3101ProjectionD11Device27 : Device := ⟨⟨46,63,19,19,7,8,422⟩, 179, 1⟩
private theorem upper3101ProjectionD11Device27_count : triStatsFast 63 19 19 7 = (5668, 204464, 67104) := by decide +kernel
private theorem upper3101ProjectionD11Device27_rank_0 : triRankChunk 46 19 19 7 64 0 0 = 76935 := by decide +kernel
private theorem upper3101ProjectionD11Device27_rank : triRankFastB 46 63 19 19 7 = 76935 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device27_rank_0
private def cML_upper3101ProjectionD11Device27_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_upper3101ProjectionD11Device27_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102]
private theorem cMF_upper3101ProjectionD11Device27_right : cFastB 19 19 7 82 19 19 = 104 := by decide +kernel
private theorem root_upper3101ProjectionD11Device27_right : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device27_right : buildCMid 19 19 7 82 (nmin (63 + 1) 19) 0 = cML_upper3101ProjectionD11Device27_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device27_right : buildRInf 8 104 200 1 = rIL_upper3101ProjectionD11Device27_right := by decide +kernel
private theorem upper3101ProjectionD11Device27_right_0 : pluckerChunk 63 19 19 7 82 8 10 cML_upper3101ProjectionD11Device27_right rIL_upper3101ProjectionD11Device27_right 104 26 75 0 0 = (62714, 759445) := by decide +kernel
private theorem upper3101ProjectionD11Device27_right_1 : pluckerChunk 63 19 19 7 82 8 10 cML_upper3101ProjectionD11Device27_right rIL_upper3101ProjectionD11Device27_right 104 26 49 62714 759445 = (127324, 2599569) := by decide +kernel
private theorem upper3101ProjectionD11Device27_right_2 : pluckerChunk 63 19 19 7 82 8 10 cML_upper3101ProjectionD11Device27_right rIL_upper3101ProjectionD11Device27_right 104 26 23 127324 2599569 = (133910, 2919481) := by decide +kernel
private theorem upper3101ProjectionD11Device27_right_3 : pluckerChunk 63 19 19 7 82 8 10 cML_upper3101ProjectionD11Device27_right rIL_upper3101ProjectionD11Device27_right 104 23 0 133910 2919481 = (133910, 2919481) := by decide +kernel
private theorem upper3101ProjectionD11Device27_right : pluckerUGFast 63 19 19 7 82 8 = (133910, 2919481) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device27_right root_upper3101ProjectionD11Device27_right cm_upper3101ProjectionD11Device27_right rl_upper3101ProjectionD11Device27_right
  rw [show 19 + 82 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device27_right_0]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device27_right_1]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device27_right_2]
  exact upper3101ProjectionD11Device27_right_3
private def cML_upper3101ProjectionD11Device27_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_upper3101ProjectionD11Device27_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem cMF_upper3101ProjectionD11Device27_left : cFastB 19 19 7 82 19 19 = 104 := by decide +kernel
private theorem root_upper3101ProjectionD11Device27_left : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device27_left : buildCMid 19 19 7 82 (nmin (63 + 1) 19) 0 = cML_upper3101ProjectionD11Device27_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device27_left : buildRInf 1 104 200 1 = rIL_upper3101ProjectionD11Device27_left := by decide +kernel
private theorem upper3101ProjectionD11Device27_left_0 : pluckerChunk 63 19 19 7 82 1 10 cML_upper3101ProjectionD11Device27_left rIL_upper3101ProjectionD11Device27_left 104 26 75 0 0 = (73691, 335166) := by decide +kernel
private theorem upper3101ProjectionD11Device27_left_1 : pluckerChunk 63 19 19 7 82 1 10 cML_upper3101ProjectionD11Device27_left rIL_upper3101ProjectionD11Device27_left 104 26 49 73691 335166 = (165790, 2069410) := by decide +kernel
private theorem upper3101ProjectionD11Device27_left_2 : pluckerChunk 63 19 19 7 82 1 10 cML_upper3101ProjectionD11Device27_left rIL_upper3101ProjectionD11Device27_left 104 26 23 165790 2069410 = (190088, 3064403) := by decide +kernel
private theorem upper3101ProjectionD11Device27_left_3 : pluckerChunk 63 19 19 7 82 1 10 cML_upper3101ProjectionD11Device27_left rIL_upper3101ProjectionD11Device27_left 104 23 0 190088 3064403 = (190095, 3064835) := by decide +kernel
private theorem upper3101ProjectionD11Device27_left : pluckerUGFast 63 19 19 7 82 1 = (190095, 3064835) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device27_left root_upper3101ProjectionD11Device27_left cm_upper3101ProjectionD11Device27_left rl_upper3101ProjectionD11Device27_left
  rw [show 19 + 82 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device27_left_0]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device27_left_1]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device27_left_2]
  exact upper3101ProjectionD11Device27_left_3
theorem upper3101ProjectionD11Device27_ok : proved 3101 3200 upper3101ProjectionD11Device27 := by
  change skewCheck 3101 3200 179 1 ⟨46,63,19,19,7,8,422⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device27_count upper3101ProjectionD11Device27_rank upper3101ProjectionD11Device27_left upper3101ProjectionD11Device27_right (by decide +kernel)

def upper3101ProjectionD11Device28 : Device := ⟨⟨52,71,21,21,9,7,100⟩, 179, 1⟩
private theorem upper3101ProjectionD11Device28_count : triStatsFast 71 21 21 9 = (7995, 324350, 106885) := by decide +kernel
private theorem upper3101ProjectionD11Device28_rank_0 : triRankChunk 52 21 21 9 70 2 0 = 122989 := by decide +kernel
private theorem upper3101ProjectionD11Device28_rank_1 : triRankChunk 52 21 21 9 2 0 122989 = 123194 := by decide +kernel
private theorem upper3101ProjectionD11Device28_rank : triRankFastB 52 71 21 21 9 = 123194 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device28_rank_0]
  exact upper3101ProjectionD11Device28_rank_1
private def cML_upper3101ProjectionD11Device28_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_upper3101ProjectionD11Device28_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem cMF_upper3101ProjectionD11Device28_right : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_upper3101ProjectionD11Device28_right : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device28_right : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_upper3101ProjectionD11Device28_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device28_right : buildRInf 7 130 200 1 = rIL_upper3101ProjectionD11Device28_right := by decide +kernel
private theorem upper3101ProjectionD11Device28_right_0 : pluckerChunk 71 21 21 9 92 7 11 cML_upper3101ProjectionD11Device28_right rIL_upper3101ProjectionD11Device28_right 130 26 87 0 0 = (84264, 881776) := by decide +kernel
private theorem upper3101ProjectionD11Device28_right_1 : pluckerChunk 71 21 21 9 92 7 11 cML_upper3101ProjectionD11Device28_right rIL_upper3101ProjectionD11Device28_right 130 26 61 84264 881776 = (199391, 3868316) := by decide +kernel
private theorem upper3101ProjectionD11Device28_right_2 : pluckerChunk 71 21 21 9 92 7 11 cML_upper3101ProjectionD11Device28_right rIL_upper3101ProjectionD11Device28_right 130 26 35 199391 3868316 = (228970, 5296604) := by decide +kernel
private theorem upper3101ProjectionD11Device28_right_3 : pluckerChunk 71 21 21 9 92 7 11 cML_upper3101ProjectionD11Device28_right rIL_upper3101ProjectionD11Device28_right 130 26 9 228970 5296604 = (228970, 5296604) := by decide +kernel
private theorem upper3101ProjectionD11Device28_right_4 : pluckerChunk 71 21 21 9 92 7 11 cML_upper3101ProjectionD11Device28_right rIL_upper3101ProjectionD11Device28_right 130 9 0 228970 5296604 = (228970, 5296604) := by decide +kernel
private theorem upper3101ProjectionD11Device28_right : pluckerUGFast 71 21 21 9 92 7 = (228970, 5296604) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device28_right root_upper3101ProjectionD11Device28_right cm_upper3101ProjectionD11Device28_right rl_upper3101ProjectionD11Device28_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device28_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device28_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device28_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device28_right_3]
  exact upper3101ProjectionD11Device28_right_4
private def cML_upper3101ProjectionD11Device28_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_upper3101ProjectionD11Device28_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_upper3101ProjectionD11Device28_left : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_upper3101ProjectionD11Device28_left : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device28_left : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_upper3101ProjectionD11Device28_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device28_left : buildRInf 1 130 200 1 = rIL_upper3101ProjectionD11Device28_left := by decide +kernel
private theorem upper3101ProjectionD11Device28_left_0 : pluckerChunk 71 21 21 9 92 1 11 cML_upper3101ProjectionD11Device28_left rIL_upper3101ProjectionD11Device28_left 130 26 87 0 0 = (94391, 391378) := by decide +kernel
private theorem upper3101ProjectionD11Device28_left_1 : pluckerChunk 71 21 21 9 92 1 11 cML_upper3101ProjectionD11Device28_left rIL_upper3101ProjectionD11Device28_left 130 26 61 94391 391378 = (241190, 2867132) := by decide +kernel
private theorem upper3101ProjectionD11Device28_left_2 : pluckerChunk 71 21 21 9 92 1 11 cML_upper3101ProjectionD11Device28_left rIL_upper3101ProjectionD11Device28_left 130 26 35 241190 2867132 = (301176, 5300223) := by decide +kernel
private theorem upper3101ProjectionD11Device28_left_3 : pluckerChunk 71 21 21 9 92 1 11 cML_upper3101ProjectionD11Device28_left rIL_upper3101ProjectionD11Device28_left 130 26 9 301176 5300223 = (304105, 5475618) := by decide +kernel
private theorem upper3101ProjectionD11Device28_left_4 : pluckerChunk 71 21 21 9 92 1 11 cML_upper3101ProjectionD11Device28_left rIL_upper3101ProjectionD11Device28_left 130 9 0 304105 5475618 = (304105, 5475618) := by decide +kernel
private theorem upper3101ProjectionD11Device28_left : pluckerUGFast 71 21 21 9 92 1 = (304105, 5475618) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device28_left root_upper3101ProjectionD11Device28_left cm_upper3101ProjectionD11Device28_left rl_upper3101ProjectionD11Device28_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device28_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device28_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device28_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device28_left_3]
  exact upper3101ProjectionD11Device28_left_4
theorem upper3101ProjectionD11Device28_ok : proved 3101 3200 upper3101ProjectionD11Device28 := by
  change skewCheck 3101 3200 179 1 ⟨52,71,21,21,9,7,100⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device28_count upper3101ProjectionD11Device28_rank upper3101ProjectionD11Device28_left upper3101ProjectionD11Device28_right (by decide +kernel)

def upper3101ProjectionD11Device29 : Device := ⟨⟨68,93,27,27,10,18,156⟩, 279, 1⟩
private theorem upper3101ProjectionD11Device29_count : triStatsFast 93 27 27 10 = (15939, 845097, 269852) := by decide +kernel
private theorem upper3101ProjectionD11Device29_rank_0 : triRankChunk 68 27 27 10 70 24 0 = 212953 := by decide +kernel
private theorem upper3101ProjectionD11Device29_rank_1 : triRankChunk 68 27 27 10 24 0 212953 = 320473 := by decide +kernel
private theorem upper3101ProjectionD11Device29_rank : triRankFastB 68 93 27 27 10 = 320473 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device29_rank_0]
  exact upper3101ProjectionD11Device29_rank_1
private def cML_upper3101ProjectionD11Device29_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_upper3101ProjectionD11Device29_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem cMF_upper3101ProjectionD11Device29_right : cFastB 27 27 10 120 27 27 = 198 := by decide +kernel
private theorem root_upper3101ProjectionD11Device29_right : Nat.sqrt 198 = 14 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device29_right : buildCMid 27 27 10 120 (nmin (93 + 1) 27) 0 = cML_upper3101ProjectionD11Device29_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device29_right : buildRInf 18 198 200 1 = rIL_upper3101ProjectionD11Device29_right := by decide +kernel
private theorem upper3101ProjectionD11Device29_right_0 : pluckerChunk 93 27 27 10 120 18 14 cML_upper3101ProjectionD11Device29_right rIL_upper3101ProjectionD11Device29_right 198 26 121 0 0 = (109563, 2289985) := by decide +kernel
private theorem upper3101ProjectionD11Device29_right_1 : pluckerChunk 93 27 27 10 120 18 14 cML_upper3101ProjectionD11Device29_right rIL_upper3101ProjectionD11Device29_right 198 26 95 109563 2289985 = (349921, 10167212) := by decide +kernel
private theorem upper3101ProjectionD11Device29_right_2 : pluckerChunk 93 27 27 10 120 18 14 cML_upper3101ProjectionD11Device29_right rIL_upper3101ProjectionD11Device29_right 198 26 69 349921 10167212 = (457124, 16331596) := by decide +kernel
private theorem upper3101ProjectionD11Device29_right_3 : pluckerChunk 93 27 27 10 120 18 14 cML_upper3101ProjectionD11Device29_right rIL_upper3101ProjectionD11Device29_right 198 26 43 457124 16331596 = (464621, 16918208) := by decide +kernel
private theorem upper3101ProjectionD11Device29_right_4 : pluckerChunk 93 27 27 10 120 18 14 cML_upper3101ProjectionD11Device29_right rIL_upper3101ProjectionD11Device29_right 198 26 17 464621 16918208 = (464621, 16918208) := by decide +kernel
private theorem upper3101ProjectionD11Device29_right_5 : pluckerChunk 93 27 27 10 120 18 14 cML_upper3101ProjectionD11Device29_right rIL_upper3101ProjectionD11Device29_right 198 17 0 464621 16918208 = (464621, 16918208) := by decide +kernel
private theorem upper3101ProjectionD11Device29_right : pluckerUGFast 93 27 27 10 120 18 = (464621, 16918208) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device29_right root_upper3101ProjectionD11Device29_right cm_upper3101ProjectionD11Device29_right rl_upper3101ProjectionD11Device29_right
  rw [show 27 + 120 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device29_right_0]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device29_right_1]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device29_right_2]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device29_right_3]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device29_right_4]
  exact upper3101ProjectionD11Device29_right_5
private def cML_upper3101ProjectionD11Device29_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_upper3101ProjectionD11Device29_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193]
private theorem cMF_upper3101ProjectionD11Device29_left : cFastB 27 27 10 120 27 27 = 198 := by decide +kernel
private theorem root_upper3101ProjectionD11Device29_left : Nat.sqrt 198 = 14 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device29_left : buildCMid 27 27 10 120 (nmin (93 + 1) 27) 0 = cML_upper3101ProjectionD11Device29_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device29_left : buildRInf 1 198 200 1 = rIL_upper3101ProjectionD11Device29_left := by decide +kernel
private theorem upper3101ProjectionD11Device29_left_0 : pluckerChunk 93 27 27 10 120 1 14 cML_upper3101ProjectionD11Device29_left rIL_upper3101ProjectionD11Device29_left 198 26 121 0 0 = (138760, 537980) := by decide +kernel
private theorem upper3101ProjectionD11Device29_left_1 : pluckerChunk 93 27 27 10 120 1 14 cML_upper3101ProjectionD11Device29_left rIL_upper3101ProjectionD11Device29_left 198 26 95 138760 537980 = (485548, 4889701) := by decide +kernel
private theorem upper3101ProjectionD11Device29_left_2 : pluckerChunk 93 27 27 10 120 1 14 cML_upper3101ProjectionD11Device29_left rIL_upper3101ProjectionD11Device29_left 198 26 69 485548 4889701 = (707796, 12885026) := by decide +kernel
private theorem upper3101ProjectionD11Device29_left_3 : pluckerChunk 93 27 27 10 120 1 14 cML_upper3101ProjectionD11Device29_left rIL_upper3101ProjectionD11Device29_left 198 26 43 707796 12885026 = (796997, 18242519) := by decide +kernel
private theorem upper3101ProjectionD11Device29_left_4 : pluckerChunk 93 27 27 10 120 1 14 cML_upper3101ProjectionD11Device29_left rIL_upper3101ProjectionD11Device29_left 198 26 17 796997 18242519 = (801967, 18640133) := by decide +kernel
private theorem upper3101ProjectionD11Device29_left_5 : pluckerChunk 93 27 27 10 120 1 14 cML_upper3101ProjectionD11Device29_left rIL_upper3101ProjectionD11Device29_left 198 17 0 801967 18640133 = (801967, 18640133) := by decide +kernel
private theorem upper3101ProjectionD11Device29_left : pluckerUGFast 93 27 27 10 120 1 = (801967, 18640133) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device29_left root_upper3101ProjectionD11Device29_left cm_upper3101ProjectionD11Device29_left rl_upper3101ProjectionD11Device29_left
  rw [show 27 + 120 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device29_left_0]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device29_left_1]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device29_left_2]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device29_left_3]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device29_left_4]
  exact upper3101ProjectionD11Device29_left_5
theorem upper3101ProjectionD11Device29_ok : proved 3101 3200 upper3101ProjectionD11Device29 := by
  change skewCheck 3101 3200 279 1 ⟨68,93,27,27,10,18,156⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device29_count upper3101ProjectionD11Device29_rank upper3101ProjectionD11Device29_left upper3101ProjectionD11Device29_right (by decide +kernel)

def upper3101ProjectionD11Device30 : Device := ⟨⟨70,96,28,28,11,14,95⟩, 279, 1⟩
private theorem upper3101ProjectionD11Device30_count : triStatsFast 96 28 28 11 = (17928, 981846, 317470) := by decide +kernel
private theorem upper3101ProjectionD11Device30_rank_0 : triRankChunk 70 28 28 11 70 27 0 = 224500 := by decide +kernel
private theorem upper3101ProjectionD11Device30_rank_1 : triRankChunk 70 28 28 11 27 0 224500 = 369137 := by decide +kernel
private theorem upper3101ProjectionD11Device30_rank : triRankFastB 70 96 28 28 11 = 369137 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device30_rank_0]
  exact upper3101ProjectionD11Device30_rank_1
private def cML_upper3101ProjectionD11Device30_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_upper3101ProjectionD11Device30_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214]
private theorem cMF_upper3101ProjectionD11Device30_right : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_upper3101ProjectionD11Device30_right : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device30_right : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_upper3101ProjectionD11Device30_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device30_right : buildRInf 14 216 200 1 = rIL_upper3101ProjectionD11Device30_right := by decide +kernel
private theorem upper3101ProjectionD11Device30_right_0 : pluckerChunk 96 28 28 11 124 14 14 cML_upper3101ProjectionD11Device30_right rIL_upper3101ProjectionD11Device30_right 216 26 126 0 0 = (122313, 2062687) := by decide +kernel
private theorem upper3101ProjectionD11Device30_right_1 : pluckerChunk 96 28 28 11 124 14 14 cML_upper3101ProjectionD11Device30_right rIL_upper3101ProjectionD11Device30_right 216 26 100 122313 2062687 = (424786, 10546124) := by decide +kernel
private theorem upper3101ProjectionD11Device30_right_2 : pluckerChunk 96 28 28 11 124 14 14 cML_upper3101ProjectionD11Device30_right rIL_upper3101ProjectionD11Device30_right 216 26 74 424786 10546124 = (583776, 18988480) := by decide +kernel
private theorem upper3101ProjectionD11Device30_right_3 : pluckerChunk 96 28 28 11 124 14 14 cML_upper3101ProjectionD11Device30_right rIL_upper3101ProjectionD11Device30_right 216 26 48 583776 18988480 = (610814, 21008778) := by decide +kernel
private theorem upper3101ProjectionD11Device30_right_4 : pluckerChunk 96 28 28 11 124 14 14 cML_upper3101ProjectionD11Device30_right rIL_upper3101ProjectionD11Device30_right 216 26 22 610814 21008778 = (610814, 21008778) := by decide +kernel
private theorem upper3101ProjectionD11Device30_right_5 : pluckerChunk 96 28 28 11 124 14 14 cML_upper3101ProjectionD11Device30_right rIL_upper3101ProjectionD11Device30_right 216 22 0 610814 21008778 = (610814, 21008778) := by decide +kernel
private theorem upper3101ProjectionD11Device30_right : pluckerUGFast 96 28 28 11 124 14 = (610814, 21008778) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device30_right root_upper3101ProjectionD11Device30_right cm_upper3101ProjectionD11Device30_right rl_upper3101ProjectionD11Device30_right
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device30_right_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device30_right_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device30_right_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device30_right_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device30_right_4]
  exact upper3101ProjectionD11Device30_right_5
private def cML_upper3101ProjectionD11Device30_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_upper3101ProjectionD11Device30_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207]
private theorem cMF_upper3101ProjectionD11Device30_left : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_upper3101ProjectionD11Device30_left : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device30_left : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_upper3101ProjectionD11Device30_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device30_left : buildRInf 1 216 200 1 = rIL_upper3101ProjectionD11Device30_left := by decide +kernel
private theorem upper3101ProjectionD11Device30_left_0 : pluckerChunk 96 28 28 11 124 1 14 cML_upper3101ProjectionD11Device30_left rIL_upper3101ProjectionD11Device30_left 216 26 126 0 0 = (144758, 557862) := by decide +kernel
private theorem upper3101ProjectionD11Device30_left_1 : pluckerChunk 96 28 28 11 124 1 14 cML_upper3101ProjectionD11Device30_left rIL_upper3101ProjectionD11Device30_left 216 26 100 144758 557862 = (540309, 5216423) := by decide +kernel
private theorem upper3101ProjectionD11Device30_left_2 : pluckerChunk 96 28 28 11 124 1 14 cML_upper3101ProjectionD11Device30_left rIL_upper3101ProjectionD11Device30_left 216 26 74 540309 5216423 = (804209, 14385037) := by decide +kernel
private theorem upper3101ProjectionD11Device30_left_3 : pluckerChunk 96 28 28 11 124 1 14 cML_upper3101ProjectionD11Device30_left rIL_upper3101ProjectionD11Device30_left 216 26 48 804209 14385037 = (922377, 21381881) := by decide +kernel
private theorem upper3101ProjectionD11Device30_left_4 : pluckerChunk 96 28 28 11 124 1 14 cML_upper3101ProjectionD11Device30_left rIL_upper3101ProjectionD11Device30_left 216 26 22 922377 21381881 = (933834, 22292835) := by decide +kernel
private theorem upper3101ProjectionD11Device30_left_5 : pluckerChunk 96 28 28 11 124 1 14 cML_upper3101ProjectionD11Device30_left rIL_upper3101ProjectionD11Device30_left 216 22 0 933834 22292835 = (933834, 22292835) := by decide +kernel
private theorem upper3101ProjectionD11Device30_left : pluckerUGFast 96 28 28 11 124 1 = (933834, 22292835) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device30_left root_upper3101ProjectionD11Device30_left cm_upper3101ProjectionD11Device30_left rl_upper3101ProjectionD11Device30_left
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device30_left_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device30_left_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device30_left_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device30_left_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device30_left_4]
  exact upper3101ProjectionD11Device30_left_5
theorem upper3101ProjectionD11Device30_ok : proved 3101 3200 upper3101ProjectionD11Device30 := by
  change skewCheck 3101 3200 279 1 ⟨70,96,28,28,11,14,95⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device30_count upper3101ProjectionD11Device30_rank upper3101ProjectionD11Device30_left upper3101ProjectionD11Device30_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper3101ProjectionD11Device31 : Device := ⟨⟨42,57,17,17,7,2,53⟩, 139, 0⟩
private theorem upper3101ProjectionD11Device31_count : triStatsFast 57 17 17 7 = (4356, 141988, 46772) := by decide +kernel
private theorem upper3101ProjectionD11Device31_rank_0 : triRankChunk 42 17 17 7 58 0 0 = 54795 := by decide +kernel
private theorem upper3101ProjectionD11Device31_rank : triRankFastB 42 57 17 17 7 = 54795 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device31_rank_0
private def cML_upper3101ProjectionD11Device31_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_upper3101ProjectionD11Device31_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem cMF_upper3101ProjectionD11Device31_right : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem root_upper3101ProjectionD11Device31_right : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device31_right : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_upper3101ProjectionD11Device31_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device31_right : buildRInf 2 88 200 1 = rIL_upper3101ProjectionD11Device31_right := by decide +kernel
private theorem upper3101ProjectionD11Device31_right_0 : pluckerChunk 57 17 17 7 74 2 9 cML_upper3101ProjectionD11Device31_right rIL_upper3101ProjectionD11Device31_right 88 26 65 0 0 = (58255, 356459) := by decide +kernel
private theorem upper3101ProjectionD11Device31_right_1 : pluckerChunk 57 17 17 7 74 2 9 cML_upper3101ProjectionD11Device31_right rIL_upper3101ProjectionD11Device31_right 88 26 39 58255 356459 = (115632, 1630143) := by decide +kernel
private theorem upper3101ProjectionD11Device31_right_2 : pluckerChunk 57 17 17 7 74 2 9 cML_upper3101ProjectionD11Device31_right rIL_upper3101ProjectionD11Device31_right 88 26 13 115632 1630143 = (122673, 1927450) := by decide +kernel
private theorem upper3101ProjectionD11Device31_right_3 : pluckerChunk 57 17 17 7 74 2 9 cML_upper3101ProjectionD11Device31_right rIL_upper3101ProjectionD11Device31_right 88 13 0 122673 1927450 = (122673, 1927450) := by decide +kernel
private theorem upper3101ProjectionD11Device31_right : pluckerUGFast 57 17 17 7 74 2 = (122673, 1927450) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device31_right root_upper3101ProjectionD11Device31_right cm_upper3101ProjectionD11Device31_right rl_upper3101ProjectionD11Device31_right
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device31_right_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device31_right_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device31_right_2]
  exact upper3101ProjectionD11Device31_right_3
private def cML_upper3101ProjectionD11Device31_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_upper3101ProjectionD11Device31_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_upper3101ProjectionD11Device31_left : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem root_upper3101ProjectionD11Device31_left : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device31_left : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_upper3101ProjectionD11Device31_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device31_left : buildRInf 0 88 200 1 = rIL_upper3101ProjectionD11Device31_left := by decide +kernel
private theorem upper3101ProjectionD11Device31_left_0 : pluckerChunk 57 17 17 7 74 0 9 cML_upper3101ProjectionD11Device31_left rIL_upper3101ProjectionD11Device31_left 88 26 65 0 0 = (61622, 224013) := by decide +kernel
private theorem upper3101ProjectionD11Device31_left_1 : pluckerChunk 57 17 17 7 74 0 9 cML_upper3101ProjectionD11Device31_left rIL_upper3101ProjectionD11Device31_left 88 26 39 61622 224013 = (129066, 1444024) := by decide +kernel
private theorem upper3101ProjectionD11Device31_left_2 : pluckerChunk 57 17 17 7 74 0 9 cML_upper3101ProjectionD11Device31_left rIL_upper3101ProjectionD11Device31_left 88 26 13 129066 1444024 = (141940, 1945571) := by decide +kernel
private theorem upper3101ProjectionD11Device31_left_3 : pluckerChunk 57 17 17 7 74 0 9 cML_upper3101ProjectionD11Device31_left rIL_upper3101ProjectionD11Device31_left 88 13 0 141940 1945571 = (141940, 1945571) := by decide +kernel
private theorem upper3101ProjectionD11Device31_left : pluckerUGFast 57 17 17 7 74 0 = (141940, 1945571) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device31_left root_upper3101ProjectionD11Device31_left cm_upper3101ProjectionD11Device31_left rl_upper3101ProjectionD11Device31_left
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device31_left_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device31_left_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device31_left_2]
  exact upper3101ProjectionD11Device31_left_3
theorem upper3101ProjectionD11Device31_ok : proved 3101 3200 upper3101ProjectionD11Device31 := by
  change skewCheck 3101 3200 139 0 ⟨42,57,17,17,7,2,53⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device31_count upper3101ProjectionD11Device31_rank upper3101ProjectionD11Device31_left upper3101ProjectionD11Device31_right (by decide +kernel)

def upper3101ProjectionD11Device32 : Device := ⟨⟨33,45,13,13,5,0,48⟩, 139, 0⟩
private theorem upper3101ProjectionD11Device32_count : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel
private theorem upper3101ProjectionD11Device32_rank_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
private theorem upper3101ProjectionD11Device32_rank : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device32_rank_0
private def cML_upper3101ProjectionD11Device32_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_upper3101ProjectionD11Device32_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_upper3101ProjectionD11Device32_right : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_upper3101ProjectionD11Device32_right : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device32_right : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_upper3101ProjectionD11Device32_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device32_right : buildRInf 0 54 200 1 = rIL_upper3101ProjectionD11Device32_right := by decide +kernel
private theorem upper3101ProjectionD11Device32_right_0 : pluckerChunk 45 13 13 5 58 0 7 cML_upper3101ProjectionD11Device32_right rIL_upper3101ProjectionD11Device32_right 54 26 45 0 0 = (33396, 156656) := by decide +kernel
private theorem upper3101ProjectionD11Device32_right_1 : pluckerChunk 45 13 13 5 58 0 7 cML_upper3101ProjectionD11Device32_right rIL_upper3101ProjectionD11Device32_right 54 26 19 33396 156656 = (54302, 592623) := by decide +kernel
private theorem upper3101ProjectionD11Device32_right_2 : pluckerChunk 45 13 13 5 58 0 7 cML_upper3101ProjectionD11Device32_right rIL_upper3101ProjectionD11Device32_right 54 19 0 54302 592623 = (54628, 605457) := by decide +kernel
private theorem upper3101ProjectionD11Device32_right : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device32_right root_upper3101ProjectionD11Device32_right cm_upper3101ProjectionD11Device32_right rl_upper3101ProjectionD11Device32_right
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device32_right_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device32_right_1]
  exact upper3101ProjectionD11Device32_right_2
private def cML_upper3101ProjectionD11Device32_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_upper3101ProjectionD11Device32_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_upper3101ProjectionD11Device32_left : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_upper3101ProjectionD11Device32_left : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device32_left : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_upper3101ProjectionD11Device32_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device32_left : buildRInf 0 54 200 1 = rIL_upper3101ProjectionD11Device32_left := by decide +kernel
private theorem upper3101ProjectionD11Device32_left_0 : pluckerChunk 45 13 13 5 58 0 7 cML_upper3101ProjectionD11Device32_left rIL_upper3101ProjectionD11Device32_left 54 26 45 0 0 = (33396, 156656) := by decide +kernel
private theorem upper3101ProjectionD11Device32_left_1 : pluckerChunk 45 13 13 5 58 0 7 cML_upper3101ProjectionD11Device32_left rIL_upper3101ProjectionD11Device32_left 54 26 19 33396 156656 = (54302, 592623) := by decide +kernel
private theorem upper3101ProjectionD11Device32_left_2 : pluckerChunk 45 13 13 5 58 0 7 cML_upper3101ProjectionD11Device32_left rIL_upper3101ProjectionD11Device32_left 54 19 0 54302 592623 = (54628, 605457) := by decide +kernel
private theorem upper3101ProjectionD11Device32_left : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device32_left root_upper3101ProjectionD11Device32_left cm_upper3101ProjectionD11Device32_left rl_upper3101ProjectionD11Device32_left
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device32_left_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device32_left_1]
  exact upper3101ProjectionD11Device32_left_2
theorem upper3101ProjectionD11Device32_ok : proved 3101 3200 upper3101ProjectionD11Device32 := by
  change skewCheck 3101 3200 139 0 ⟨33,45,13,13,5,0,48⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device32_count upper3101ProjectionD11Device32_rank upper3101ProjectionD11Device32_left upper3101ProjectionD11Device32_right (by decide +kernel)

def upper3101ProjectionD11Device33 : Device := ⟨⟨30,41,11,11,4,0,86⟩, 139, 0⟩
private theorem upper3101ProjectionD11Device33_count : triStatsFast 41 11 11 4 = (1460, 33800, 9930) := by decide +kernel
private theorem upper3101ProjectionD11Device33_rank_0 : triRankChunk 30 11 11 4 42 0 0 = 13330 := by decide +kernel
private theorem upper3101ProjectionD11Device33_rank : triRankFastB 30 41 11 11 4 = 13330 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device33_rank_0
private def cML_upper3101ProjectionD11Device33_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_upper3101ProjectionD11Device33_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_upper3101ProjectionD11Device33_right : cFastB 11 11 4 52 11 11 = 40 := by decide +kernel
private theorem root_upper3101ProjectionD11Device33_right : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device33_right : buildCMid 11 11 4 52 (nmin (41 + 1) 11) 0 = cML_upper3101ProjectionD11Device33_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device33_right : buildRInf 0 40 200 1 = rIL_upper3101ProjectionD11Device33_right := by decide +kernel
private theorem upper3101ProjectionD11Device33_right_0 : pluckerChunk 41 11 11 4 52 0 6 cML_upper3101ProjectionD11Device33_right rIL_upper3101ProjectionD11Device33_right 40 26 37 0 0 = (23491, 127342) := by decide +kernel
private theorem upper3101ProjectionD11Device33_right_1 : pluckerChunk 41 11 11 4 52 0 6 cML_upper3101ProjectionD11Device33_right rIL_upper3101ProjectionD11Device33_right 40 26 11 23491 127342 = (33765, 350227) := by decide +kernel
private theorem upper3101ProjectionD11Device33_right_2 : pluckerChunk 41 11 11 4 52 0 6 cML_upper3101ProjectionD11Device33_right rIL_upper3101ProjectionD11Device33_right 40 11 0 33765 350227 = (33765, 350227) := by decide +kernel
private theorem upper3101ProjectionD11Device33_right : pluckerUGFast 41 11 11 4 52 0 = (33765, 350227) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device33_right root_upper3101ProjectionD11Device33_right cm_upper3101ProjectionD11Device33_right rl_upper3101ProjectionD11Device33_right
  rw [show 11 + 52 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device33_right_0]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device33_right_1]
  exact upper3101ProjectionD11Device33_right_2
private def cML_upper3101ProjectionD11Device33_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_upper3101ProjectionD11Device33_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_upper3101ProjectionD11Device33_left : cFastB 11 11 4 52 11 11 = 40 := by decide +kernel
private theorem root_upper3101ProjectionD11Device33_left : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device33_left : buildCMid 11 11 4 52 (nmin (41 + 1) 11) 0 = cML_upper3101ProjectionD11Device33_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device33_left : buildRInf 0 40 200 1 = rIL_upper3101ProjectionD11Device33_left := by decide +kernel
private theorem upper3101ProjectionD11Device33_left_0 : pluckerChunk 41 11 11 4 52 0 6 cML_upper3101ProjectionD11Device33_left rIL_upper3101ProjectionD11Device33_left 40 26 37 0 0 = (23491, 127342) := by decide +kernel
private theorem upper3101ProjectionD11Device33_left_1 : pluckerChunk 41 11 11 4 52 0 6 cML_upper3101ProjectionD11Device33_left rIL_upper3101ProjectionD11Device33_left 40 26 11 23491 127342 = (33765, 350227) := by decide +kernel
private theorem upper3101ProjectionD11Device33_left_2 : pluckerChunk 41 11 11 4 52 0 6 cML_upper3101ProjectionD11Device33_left rIL_upper3101ProjectionD11Device33_left 40 11 0 33765 350227 = (33765, 350227) := by decide +kernel
private theorem upper3101ProjectionD11Device33_left : pluckerUGFast 41 11 11 4 52 0 = (33765, 350227) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device33_left root_upper3101ProjectionD11Device33_left cm_upper3101ProjectionD11Device33_left rl_upper3101ProjectionD11Device33_left
  rw [show 11 + 52 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device33_left_0]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device33_left_1]
  exact upper3101ProjectionD11Device33_left_2
theorem upper3101ProjectionD11Device33_ok : proved 3101 3200 upper3101ProjectionD11Device33 := by
  change skewCheck 3101 3200 139 0 ⟨30,41,11,11,4,0,86⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device33_count upper3101ProjectionD11Device33_rank upper3101ProjectionD11Device33_left upper3101ProjectionD11Device33_right (by decide +kernel)

def upper3101ProjectionD11Device34 : Device := ⟨⟨59,81,23,23,8,15,269⟩, 279, 1⟩
private theorem upper3101ProjectionD11Device34_count : triStatsFast 81 23 23 8 = (10152, 467520, 144876) := by decide +kernel
private theorem upper3101ProjectionD11Device34_rank_0 : triRankChunk 59 23 23 8 70 12 0 = 159312 := by decide +kernel
private theorem upper3101ProjectionD11Device34_rank_1 : triRankChunk 59 23 23 8 12 0 159312 = 177300 := by decide +kernel
private theorem upper3101ProjectionD11Device34_rank : triRankFastB 59 81 23 23 8 = 177300 := by
  apply triRankFastB_of_chunk
  rw [show 81 + 1 = 70 + 12 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device34_rank_0]
  exact upper3101ProjectionD11Device34_rank_1
private def cML_upper3101ProjectionD11Device34_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_upper3101ProjectionD11Device34_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127]
private theorem cMF_upper3101ProjectionD11Device34_right : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_upper3101ProjectionD11Device34_right : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device34_right : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_upper3101ProjectionD11Device34_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device34_right : buildRInf 15 144 200 1 = rIL_upper3101ProjectionD11Device34_right := by decide +kernel
private theorem upper3101ProjectionD11Device34_right_0 : pluckerChunk 81 23 23 8 104 15 12 cML_upper3101ProjectionD11Device34_right rIL_upper3101ProjectionD11Device34_right 144 26 101 0 0 = (89352, 1629689) := by decide +kernel
private theorem upper3101ProjectionD11Device34_right_1 : pluckerChunk 81 23 23 8 104 15 12 cML_upper3101ProjectionD11Device34_right rIL_upper3101ProjectionD11Device34_right 144 26 75 89352 1629689 = (224968, 6099479) := by decide +kernel
private theorem upper3101ProjectionD11Device34_right_2 : pluckerChunk 81 23 23 8 104 15 12 cML_upper3101ProjectionD11Device34_right rIL_upper3101ProjectionD11Device34_right 144 26 49 224968 6099479 = (264536, 8315178) := by decide +kernel
private theorem upper3101ProjectionD11Device34_right_3 : pluckerChunk 81 23 23 8 104 15 12 cML_upper3101ProjectionD11Device34_right rIL_upper3101ProjectionD11Device34_right 144 26 23 264536 8315178 = (264553, 8316519) := by decide +kernel
private theorem upper3101ProjectionD11Device34_right_4 : pluckerChunk 81 23 23 8 104 15 12 cML_upper3101ProjectionD11Device34_right rIL_upper3101ProjectionD11Device34_right 144 23 0 264553 8316519 = (264553, 8316519) := by decide +kernel
private theorem upper3101ProjectionD11Device34_right : pluckerUGFast 81 23 23 8 104 15 = (264553, 8316519) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device34_right root_upper3101ProjectionD11Device34_right cm_upper3101ProjectionD11Device34_right rl_upper3101ProjectionD11Device34_right
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device34_right_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device34_right_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device34_right_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device34_right_3]
  exact upper3101ProjectionD11Device34_right_4
private def cML_upper3101ProjectionD11Device34_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_upper3101ProjectionD11Device34_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem cMF_upper3101ProjectionD11Device34_left : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_upper3101ProjectionD11Device34_left : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device34_left : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_upper3101ProjectionD11Device34_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device34_left : buildRInf 1 144 200 1 = rIL_upper3101ProjectionD11Device34_left := by decide +kernel
private theorem upper3101ProjectionD11Device34_left_0 : pluckerChunk 81 23 23 8 104 1 12 cML_upper3101ProjectionD11Device34_left rIL_upper3101ProjectionD11Device34_left 144 26 101 0 0 = (112485, 457703) := by decide +kernel
private theorem upper3101ProjectionD11Device34_left_1 : pluckerChunk 81 23 23 8 104 1 12 cML_upper3101ProjectionD11Device34_left rIL_upper3101ProjectionD11Device34_left 144 26 75 112485 457703 = (314404, 3632348) := by decide +kernel
private theorem upper3101ProjectionD11Device34_left_2 : pluckerChunk 81 23 23 8 104 1 12 cML_upper3101ProjectionD11Device34_left rIL_upper3101ProjectionD11Device34_left 144 26 49 314404 3632348 = (421004, 7898896) := by decide +kernel
private theorem upper3101ProjectionD11Device34_left_3 : pluckerChunk 81 23 23 8 104 1 12 cML_upper3101ProjectionD11Device34_left rIL_upper3101ProjectionD11Device34_left 144 26 23 421004 7898896 = (440330, 9081902) := by decide +kernel
private theorem upper3101ProjectionD11Device34_left_4 : pluckerChunk 81 23 23 8 104 1 12 cML_upper3101ProjectionD11Device34_left rIL_upper3101ProjectionD11Device34_left 144 23 0 440330 9081902 = (440330, 9081902) := by decide +kernel
private theorem upper3101ProjectionD11Device34_left : pluckerUGFast 81 23 23 8 104 1 = (440330, 9081902) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device34_left root_upper3101ProjectionD11Device34_left cm_upper3101ProjectionD11Device34_left rl_upper3101ProjectionD11Device34_left
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device34_left_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device34_left_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device34_left_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device34_left_3]
  exact upper3101ProjectionD11Device34_left_4
theorem upper3101ProjectionD11Device34_ok : proved 3101 3200 upper3101ProjectionD11Device34 := by
  change skewCheck 3101 3200 279 1 ⟨59,81,23,23,8,15,269⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device34_count upper3101ProjectionD11Device34_rank upper3101ProjectionD11Device34_left upper3101ProjectionD11Device34_right (by decide +kernel)

def upper3101ProjectionD11Device35 : Device := ⟨⟨42,57,17,17,7,8,577⟩, 139, 0⟩
private theorem upper3101ProjectionD11Device35_count : triStatsFast 57 17 17 7 = (4356, 141988, 46772) := by decide +kernel
private theorem upper3101ProjectionD11Device35_rank_0 : triRankChunk 42 17 17 7 58 0 0 = 54795 := by decide +kernel
private theorem upper3101ProjectionD11Device35_rank : triRankFastB 42 57 17 17 7 = 54795 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device35_rank_0
private def cML_upper3101ProjectionD11Device35_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_upper3101ProjectionD11Device35_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74]
private theorem cMF_upper3101ProjectionD11Device35_right : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem root_upper3101ProjectionD11Device35_right : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device35_right : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_upper3101ProjectionD11Device35_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device35_right : buildRInf 8 88 200 1 = rIL_upper3101ProjectionD11Device35_right := by decide +kernel
private theorem upper3101ProjectionD11Device35_right_0 : pluckerChunk 57 17 17 7 74 8 9 cML_upper3101ProjectionD11Device35_right rIL_upper3101ProjectionD11Device35_right 88 26 65 0 0 = (49499, 626700) := by decide +kernel
private theorem upper3101ProjectionD11Device35_right_1 : pluckerChunk 57 17 17 7 74 8 9 cML_upper3101ProjectionD11Device35_right rIL_upper3101ProjectionD11Device35_right 88 26 39 49499 626700 = (88894, 1779458) := by decide +kernel
private theorem upper3101ProjectionD11Device35_right_2 : pluckerChunk 57 17 17 7 74 8 9 cML_upper3101ProjectionD11Device35_right rIL_upper3101ProjectionD11Device35_right 88 26 13 88894 1779458 = (89955, 1831145) := by decide +kernel
private theorem upper3101ProjectionD11Device35_right_3 : pluckerChunk 57 17 17 7 74 8 9 cML_upper3101ProjectionD11Device35_right rIL_upper3101ProjectionD11Device35_right 88 13 0 89955 1831145 = (89955, 1831145) := by decide +kernel
private theorem upper3101ProjectionD11Device35_right : pluckerUGFast 57 17 17 7 74 8 = (89955, 1831145) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device35_right root_upper3101ProjectionD11Device35_right cm_upper3101ProjectionD11Device35_right rl_upper3101ProjectionD11Device35_right
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device35_right_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device35_right_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device35_right_2]
  exact upper3101ProjectionD11Device35_right_3
private def cML_upper3101ProjectionD11Device35_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_upper3101ProjectionD11Device35_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_upper3101ProjectionD11Device35_left : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem root_upper3101ProjectionD11Device35_left : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device35_left : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_upper3101ProjectionD11Device35_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device35_left : buildRInf 0 88 200 1 = rIL_upper3101ProjectionD11Device35_left := by decide +kernel
private theorem upper3101ProjectionD11Device35_left_0 : pluckerChunk 57 17 17 7 74 0 9 cML_upper3101ProjectionD11Device35_left rIL_upper3101ProjectionD11Device35_left 88 26 65 0 0 = (61622, 224013) := by decide +kernel
private theorem upper3101ProjectionD11Device35_left_1 : pluckerChunk 57 17 17 7 74 0 9 cML_upper3101ProjectionD11Device35_left rIL_upper3101ProjectionD11Device35_left 88 26 39 61622 224013 = (129066, 1444024) := by decide +kernel
private theorem upper3101ProjectionD11Device35_left_2 : pluckerChunk 57 17 17 7 74 0 9 cML_upper3101ProjectionD11Device35_left rIL_upper3101ProjectionD11Device35_left 88 26 13 129066 1444024 = (141940, 1945571) := by decide +kernel
private theorem upper3101ProjectionD11Device35_left_3 : pluckerChunk 57 17 17 7 74 0 9 cML_upper3101ProjectionD11Device35_left rIL_upper3101ProjectionD11Device35_left 88 13 0 141940 1945571 = (141940, 1945571) := by decide +kernel
private theorem upper3101ProjectionD11Device35_left : pluckerUGFast 57 17 17 7 74 0 = (141940, 1945571) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device35_left root_upper3101ProjectionD11Device35_left cm_upper3101ProjectionD11Device35_left rl_upper3101ProjectionD11Device35_left
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device35_left_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device35_left_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device35_left_2]
  exact upper3101ProjectionD11Device35_left_3
theorem upper3101ProjectionD11Device35_ok : proved 3101 3200 upper3101ProjectionD11Device35 := by
  change skewCheck 3101 3200 139 0 ⟨42,57,17,17,7,8,577⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device35_count upper3101ProjectionD11Device35_rank upper3101ProjectionD11Device35_left upper3101ProjectionD11Device35_right (by decide +kernel)

def upper3101ProjectionD11Device36 : Device := ⟨⟨40,55,16,16,6,5,176⟩, 139, 0⟩
private theorem upper3101ProjectionD11Device36_count : triStatsFast 55 16 16 6 = (3696, 115885, 36890) := by decide +kernel
private theorem upper3101ProjectionD11Device36_rank_0 : triRankChunk 40 16 16 6 56 0 0 = 43771 := by decide +kernel
private theorem upper3101ProjectionD11Device36_rank : triRankFastB 40 55 16 16 6 = 43771 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device36_rank_0
private def cML_upper3101ProjectionD11Device36_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_upper3101ProjectionD11Device36_right : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem cMF_upper3101ProjectionD11Device36_right : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem root_upper3101ProjectionD11Device36_right : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device36_right : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_upper3101ProjectionD11Device36_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device36_right : buildRInf 5 77 200 1 = rIL_upper3101ProjectionD11Device36_right := by decide +kernel
private theorem upper3101ProjectionD11Device36_right_0 : pluckerChunk 55 16 16 6 71 5 8 cML_upper3101ProjectionD11Device36_right rIL_upper3101ProjectionD11Device36_right 77 26 61 0 0 = (46840, 464786) := by decide +kernel
private theorem upper3101ProjectionD11Device36_right_1 : pluckerChunk 55 16 16 6 71 5 8 cML_upper3101ProjectionD11Device36_right rIL_upper3101ProjectionD11Device36_right 77 26 35 46840 464786 = (82890, 1440044) := by decide +kernel
private theorem upper3101ProjectionD11Device36_right_2 : pluckerChunk 55 16 16 6 71 5 8 cML_upper3101ProjectionD11Device36_right rIL_upper3101ProjectionD11Device36_right 77 26 9 82890 1440044 = (84120, 1497042) := by decide +kernel
private theorem upper3101ProjectionD11Device36_right_3 : pluckerChunk 55 16 16 6 71 5 8 cML_upper3101ProjectionD11Device36_right rIL_upper3101ProjectionD11Device36_right 77 9 0 84120 1497042 = (84120, 1497042) := by decide +kernel
private theorem upper3101ProjectionD11Device36_right : pluckerUGFast 55 16 16 6 71 5 = (84120, 1497042) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device36_right root_upper3101ProjectionD11Device36_right cm_upper3101ProjectionD11Device36_right rl_upper3101ProjectionD11Device36_right
  rw [show 16 + 71 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device36_right_0]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device36_right_1]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device36_right_2]
  exact upper3101ProjectionD11Device36_right_3
private def cML_upper3101ProjectionD11Device36_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_upper3101ProjectionD11Device36_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_upper3101ProjectionD11Device36_left : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem root_upper3101ProjectionD11Device36_left : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device36_left : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_upper3101ProjectionD11Device36_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device36_left : buildRInf 0 77 200 1 = rIL_upper3101ProjectionD11Device36_left := by decide +kernel
private theorem upper3101ProjectionD11Device36_left_0 : pluckerChunk 55 16 16 6 71 0 8 cML_upper3101ProjectionD11Device36_left rIL_upper3101ProjectionD11Device36_left 77 26 61 0 0 = (54362, 212155) := by decide +kernel
private theorem upper3101ProjectionD11Device36_left_1 : pluckerChunk 55 16 16 6 71 0 8 cML_upper3101ProjectionD11Device36_left rIL_upper3101ProjectionD11Device36_left 77 26 35 54362 212155 = (107837, 1235982) := by decide +kernel
private theorem upper3101ProjectionD11Device36_left_2 : pluckerChunk 55 16 16 6 71 0 8 cML_upper3101ProjectionD11Device36_left rIL_upper3101ProjectionD11Device36_left 77 26 9 107837 1235982 = (115747, 1547490) := by decide +kernel
private theorem upper3101ProjectionD11Device36_left_3 : pluckerChunk 55 16 16 6 71 0 8 cML_upper3101ProjectionD11Device36_left rIL_upper3101ProjectionD11Device36_left 77 9 0 115747 1547490 = (115747, 1547490) := by decide +kernel
private theorem upper3101ProjectionD11Device36_left : pluckerUGFast 55 16 16 6 71 0 = (115747, 1547490) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device36_left root_upper3101ProjectionD11Device36_left cm_upper3101ProjectionD11Device36_left rl_upper3101ProjectionD11Device36_left
  rw [show 16 + 71 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device36_left_0]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device36_left_1]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device36_left_2]
  exact upper3101ProjectionD11Device36_left_3
theorem upper3101ProjectionD11Device36_ok : proved 3101 3200 upper3101ProjectionD11Device36 := by
  change skewCheck 3101 3200 139 0 ⟨40,55,16,16,6,5,176⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device36_count upper3101ProjectionD11Device36_rank upper3101ProjectionD11Device36_left upper3101ProjectionD11Device36_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper3101ProjectionD11Device37 : Device := ⟨⟨62,85,24,24,9,16,141⟩, 229, 0⟩
private theorem upper3101ProjectionD11Device37_count : triStatsFast 85 24 24 9 = (11840, 571880, 178430) := by decide +kernel
private theorem upper3101ProjectionD11Device37_rank_0 : triRankChunk 62 24 24 9 70 16 0 = 178905 := by decide +kernel
private theorem upper3101ProjectionD11Device37_rank_1 : triRankChunk 62 24 24 9 16 0 178905 = 217615 := by decide +kernel
private theorem upper3101ProjectionD11Device37_rank : triRankFastB 62 85 24 24 9 = 217615 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device37_rank_0]
  exact upper3101ProjectionD11Device37_rank_1
private def cML_upper3101ProjectionD11Device37_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_upper3101ProjectionD11Device37_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem cMF_upper3101ProjectionD11Device37_right : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem root_upper3101ProjectionD11Device37_right : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device37_right : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_upper3101ProjectionD11Device37_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device37_right : buildRInf 16 160 200 1 = rIL_upper3101ProjectionD11Device37_right := by decide +kernel
private theorem upper3101ProjectionD11Device37_right_0 : pluckerChunk 85 24 24 9 109 16 12 cML_upper3101ProjectionD11Device37_right rIL_upper3101ProjectionD11Device37_right 160 26 107 0 0 = (97407, 1853930) := by decide +kernel
private theorem upper3101ProjectionD11Device37_right_1 : pluckerChunk 85 24 24 9 109 16 12 cML_upper3101ProjectionD11Device37_right rIL_upper3101ProjectionD11Device37_right 160 26 81 97407 1853930 = (262689, 7319884) := by decide +kernel
private theorem upper3101ProjectionD11Device37_right_2 : pluckerChunk 85 24 24 9 109 16 12 cML_upper3101ProjectionD11Device37_right rIL_upper3101ProjectionD11Device37_right 160 26 55 262689 7319884 = (320221, 10592118) := by decide +kernel
private theorem upper3101ProjectionD11Device37_right_3 : pluckerChunk 85 24 24 9 109 16 12 cML_upper3101ProjectionD11Device37_right rIL_upper3101ProjectionD11Device37_right 160 26 29 320221 10592118 = (320797, 10637052) := by decide +kernel
private theorem upper3101ProjectionD11Device37_right_4 : pluckerChunk 85 24 24 9 109 16 12 cML_upper3101ProjectionD11Device37_right rIL_upper3101ProjectionD11Device37_right 160 26 3 320797 10637052 = (320797, 10637052) := by decide +kernel
private theorem upper3101ProjectionD11Device37_right_5 : pluckerChunk 85 24 24 9 109 16 12 cML_upper3101ProjectionD11Device37_right rIL_upper3101ProjectionD11Device37_right 160 3 0 320797 10637052 = (320797, 10637052) := by decide +kernel
private theorem upper3101ProjectionD11Device37_right : pluckerUGFast 85 24 24 9 109 16 = (320797, 10637052) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device37_right root_upper3101ProjectionD11Device37_right cm_upper3101ProjectionD11Device37_right rl_upper3101ProjectionD11Device37_right
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device37_right_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device37_right_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device37_right_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device37_right_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device37_right_4]
  exact upper3101ProjectionD11Device37_right_5
private def cML_upper3101ProjectionD11Device37_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_upper3101ProjectionD11Device37_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156]
private theorem cMF_upper3101ProjectionD11Device37_left : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem root_upper3101ProjectionD11Device37_left : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device37_left : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_upper3101ProjectionD11Device37_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device37_left : buildRInf 0 160 200 1 = rIL_upper3101ProjectionD11Device37_left := by decide +kernel
private theorem upper3101ProjectionD11Device37_left_0 : pluckerChunk 85 24 24 9 109 0 12 cML_upper3101ProjectionD11Device37_left rIL_upper3101ProjectionD11Device37_left 160 26 107 0 0 = (124545, 363969) := by decide +kernel
private theorem upper3101ProjectionD11Device37_left_1 : pluckerChunk 85 24 24 9 109 0 12 cML_upper3101ProjectionD11Device37_left rIL_upper3101ProjectionD11Device37_left 160 26 81 124545 363969 = (376946, 3571014) := by decide +kernel
private theorem upper3101ProjectionD11Device37_left_2 : pluckerChunk 85 24 24 9 109 0 12 cML_upper3101ProjectionD11Device37_left rIL_upper3101ProjectionD11Device37_left 160 26 55 376946 3571014 = (526238, 9013906) := by decide +kernel
private theorem upper3101ProjectionD11Device37_left_3 : pluckerChunk 85 24 24 9 109 0 12 cML_upper3101ProjectionD11Device37_left rIL_upper3101ProjectionD11Device37_left 160 26 29 526238 9013906 = (570670, 11649570) := by decide +kernel
private theorem upper3101ProjectionD11Device37_left_4 : pluckerChunk 85 24 24 9 109 0 12 cML_upper3101ProjectionD11Device37_left rIL_upper3101ProjectionD11Device37_left 160 26 3 570670 11649570 = (570966, 11673088) := by decide +kernel
private theorem upper3101ProjectionD11Device37_left_5 : pluckerChunk 85 24 24 9 109 0 12 cML_upper3101ProjectionD11Device37_left rIL_upper3101ProjectionD11Device37_left 160 3 0 570966 11673088 = (570966, 11673088) := by decide +kernel
private theorem upper3101ProjectionD11Device37_left : pluckerUGFast 85 24 24 9 109 0 = (570966, 11673088) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device37_left root_upper3101ProjectionD11Device37_left cm_upper3101ProjectionD11Device37_left rl_upper3101ProjectionD11Device37_left
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device37_left_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device37_left_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device37_left_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device37_left_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device37_left_4]
  exact upper3101ProjectionD11Device37_left_5
theorem upper3101ProjectionD11Device37_ok : proved 3101 3200 upper3101ProjectionD11Device37 := by
  change skewCheck 3101 3200 229 0 ⟨62,85,24,24,9,16,141⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device37_count upper3101ProjectionD11Device37_rank upper3101ProjectionD11Device37_left upper3101ProjectionD11Device37_right (by decide +kernel)

def upper3101ProjectionD11Device38 : Device := ⟨⟨61,83,26,26,11,12,77⟩, 229, 0⟩
private theorem upper3101ProjectionD11Device38_count : triStatsFast 83 26 26 11 = (13632, 651152, 225518) := by decide +kernel
private theorem upper3101ProjectionD11Device38_rank_0 : triRankChunk 61 26 26 11 70 14 0 = 216055 := by decide +kernel
private theorem upper3101ProjectionD11Device38_rank_1 : triRankChunk 61 26 26 11 14 0 216055 = 244562 := by decide +kernel
private theorem upper3101ProjectionD11Device38_rank : triRankFastB 61 83 26 26 11 = 244562 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device38_rank_0]
  exact upper3101ProjectionD11Device38_rank_1
private def cML_upper3101ProjectionD11Device38_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_upper3101ProjectionD11Device38_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186]
private theorem cMF_upper3101ProjectionD11Device38_right : cFastB 26 26 11 109 26 26 = 192 := by decide +kernel
private theorem root_upper3101ProjectionD11Device38_right : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device38_right : buildCMid 26 26 11 109 (nmin (83 + 1) 26) 0 = cML_upper3101ProjectionD11Device38_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device38_right : buildRInf 12 192 200 1 = rIL_upper3101ProjectionD11Device38_right := by decide +kernel
private theorem upper3101ProjectionD11Device38_right_0 : pluckerChunk 83 26 26 11 109 12 13 cML_upper3101ProjectionD11Device38_right rIL_upper3101ProjectionD11Device38_right 192 26 109 0 0 = (103327, 1536604) := by decide +kernel
private theorem upper3101ProjectionD11Device38_right_1 : pluckerChunk 83 26 26 11 109 12 13 cML_upper3101ProjectionD11Device38_right rIL_upper3101ProjectionD11Device38_right 192 26 83 103327 1536604 = (316489, 7333290) := by decide +kernel
private theorem upper3101ProjectionD11Device38_right_2 : pluckerChunk 83 26 26 11 109 12 13 cML_upper3101ProjectionD11Device38_right rIL_upper3101ProjectionD11Device38_right 192 26 57 316489 7333290 = (399995, 11633590) := by decide +kernel
private theorem upper3101ProjectionD11Device38_right_3 : pluckerChunk 83 26 26 11 109 12 13 cML_upper3101ProjectionD11Device38_right rIL_upper3101ProjectionD11Device38_right 192 26 31 399995 11633590 = (402550, 11818005) := by decide +kernel
private theorem upper3101ProjectionD11Device38_right_4 : pluckerChunk 83 26 26 11 109 12 13 cML_upper3101ProjectionD11Device38_right rIL_upper3101ProjectionD11Device38_right 192 26 5 402550 11818005 = (402550, 11818005) := by decide +kernel
private theorem upper3101ProjectionD11Device38_right_5 : pluckerChunk 83 26 26 11 109 12 13 cML_upper3101ProjectionD11Device38_right rIL_upper3101ProjectionD11Device38_right 192 5 0 402550 11818005 = (402550, 11818005) := by decide +kernel
private theorem upper3101ProjectionD11Device38_right : pluckerUGFast 83 26 26 11 109 12 = (402550, 11818005) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device38_right root_upper3101ProjectionD11Device38_right cm_upper3101ProjectionD11Device38_right rl_upper3101ProjectionD11Device38_right
  rw [show 26 + 109 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device38_right_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device38_right_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device38_right_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device38_right_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device38_right_4]
  exact upper3101ProjectionD11Device38_right_5
private def cML_upper3101ProjectionD11Device38_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_upper3101ProjectionD11Device38_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182]
private theorem cMF_upper3101ProjectionD11Device38_left : cFastB 26 26 11 109 26 26 = 192 := by decide +kernel
private theorem root_upper3101ProjectionD11Device38_left : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device38_left : buildCMid 26 26 11 109 (nmin (83 + 1) 26) 0 = cML_upper3101ProjectionD11Device38_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device38_left : buildRInf 0 192 200 1 = rIL_upper3101ProjectionD11Device38_left := by decide +kernel
private theorem upper3101ProjectionD11Device38_left_0 : pluckerChunk 83 26 26 11 109 0 13 cML_upper3101ProjectionD11Device38_left rIL_upper3101ProjectionD11Device38_left 192 26 109 0 0 = (124049, 354482) := by decide +kernel
private theorem upper3101ProjectionD11Device38_left_1 : pluckerChunk 83 26 26 11 109 0 13 cML_upper3101ProjectionD11Device38_left rIL_upper3101ProjectionD11Device38_left 192 26 83 124049 354482 = (421111, 3618646) := by decide +kernel
private theorem upper3101ProjectionD11Device38_left_2 : pluckerChunk 83 26 26 11 109 0 13 cML_upper3101ProjectionD11Device38_left rIL_upper3101ProjectionD11Device38_left 192 26 57 421111 3618646 = (598301, 9605432) := by decide +kernel
private theorem upper3101ProjectionD11Device38_left_3 : pluckerChunk 83 26 26 11 109 0 13 cML_upper3101ProjectionD11Device38_left rIL_upper3101ProjectionD11Device38_left 192 26 31 598301 9605432 = (650539, 12562847) := by decide +kernel
private theorem upper3101ProjectionD11Device38_left_4 : pluckerChunk 83 26 26 11 109 0 13 cML_upper3101ProjectionD11Device38_left rIL_upper3101ProjectionD11Device38_left 192 26 5 650539 12562847 = (650945, 12594044) := by decide +kernel
private theorem upper3101ProjectionD11Device38_left_5 : pluckerChunk 83 26 26 11 109 0 13 cML_upper3101ProjectionD11Device38_left rIL_upper3101ProjectionD11Device38_left 192 5 0 650945 12594044 = (650945, 12594044) := by decide +kernel
private theorem upper3101ProjectionD11Device38_left : pluckerUGFast 83 26 26 11 109 0 = (650945, 12594044) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device38_left root_upper3101ProjectionD11Device38_left cm_upper3101ProjectionD11Device38_left rl_upper3101ProjectionD11Device38_left
  rw [show 26 + 109 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device38_left_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device38_left_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device38_left_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device38_left_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device38_left_4]
  exact upper3101ProjectionD11Device38_left_5
theorem upper3101ProjectionD11Device38_ok : proved 3101 3200 upper3101ProjectionD11Device38 := by
  change skewCheck 3101 3200 229 0 ⟨61,83,26,26,11,12,77⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device38_count upper3101ProjectionD11Device38_rank upper3101ProjectionD11Device38_left upper3101ProjectionD11Device38_right (by decide +kernel)

def upper3101ProjectionD11Device39 : Device := ⟨⟨38,52,15,15,6,2,58⟩, 229, 0⟩
private theorem upper3101ProjectionD11Device39_count : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel
private theorem upper3101ProjectionD11Device39_rank_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
private theorem upper3101ProjectionD11Device39_rank : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device39_rank_0
private def cML_upper3101ProjectionD11Device39_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_upper3101ProjectionD11Device39_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63]
private theorem cMF_upper3101ProjectionD11Device39_right : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_upper3101ProjectionD11Device39_right : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device39_right : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_upper3101ProjectionD11Device39_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device39_right : buildRInf 2 70 200 1 = rIL_upper3101ProjectionD11Device39_right := by decide +kernel
private theorem upper3101ProjectionD11Device39_right_0 : pluckerChunk 52 15 15 6 67 2 8 cML_upper3101ProjectionD11Device39_right rIL_upper3101ProjectionD11Device39_right 70 26 56 0 0 = (44735, 302915) := by decide +kernel
private theorem upper3101ProjectionD11Device39_right_1 : pluckerChunk 52 15 15 6 67 2 8 cML_upper3101ProjectionD11Device39_right rIL_upper3101ProjectionD11Device39_right 70 26 30 44735 302915 = (79082, 1116377) := by decide +kernel
private theorem upper3101ProjectionD11Device39_right_2 : pluckerChunk 52 15 15 6 67 2 8 cML_upper3101ProjectionD11Device39_right rIL_upper3101ProjectionD11Device39_right 70 26 4 79082 1116377 = (80657, 1183604) := by decide +kernel
private theorem upper3101ProjectionD11Device39_right_3 : pluckerChunk 52 15 15 6 67 2 8 cML_upper3101ProjectionD11Device39_right rIL_upper3101ProjectionD11Device39_right 70 4 0 80657 1183604 = (80657, 1183604) := by decide +kernel
private theorem upper3101ProjectionD11Device39_right : pluckerUGFast 52 15 15 6 67 2 = (80657, 1183604) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device39_right root_upper3101ProjectionD11Device39_right cm_upper3101ProjectionD11Device39_right rl_upper3101ProjectionD11Device39_right
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device39_right_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device39_right_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device39_right_2]
  exact upper3101ProjectionD11Device39_right_3
private def cML_upper3101ProjectionD11Device39_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_upper3101ProjectionD11Device39_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_upper3101ProjectionD11Device39_left : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_upper3101ProjectionD11Device39_left : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device39_left : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_upper3101ProjectionD11Device39_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device39_left : buildRInf 0 70 200 1 = rIL_upper3101ProjectionD11Device39_left := by decide +kernel
private theorem upper3101ProjectionD11Device39_left_0 : pluckerChunk 52 15 15 6 67 0 8 cML_upper3101ProjectionD11Device39_left rIL_upper3101ProjectionD11Device39_left 70 26 56 0 0 = (47930, 196465) := by decide +kernel
private theorem upper3101ProjectionD11Device39_left_1 : pluckerChunk 52 15 15 6 67 0 8 cML_upper3101ProjectionD11Device39_left rIL_upper3101ProjectionD11Device39_left 70 26 30 47930 196465 = (90117, 1032963) := by decide +kernel
private theorem upper3101ProjectionD11Device39_left_2 : pluckerChunk 52 15 15 6 67 0 8 cML_upper3101ProjectionD11Device39_left rIL_upper3101ProjectionD11Device39_left 70 26 4 90117 1032963 = (94281, 1196578) := by decide +kernel
private theorem upper3101ProjectionD11Device39_left_3 : pluckerChunk 52 15 15 6 67 0 8 cML_upper3101ProjectionD11Device39_left rIL_upper3101ProjectionD11Device39_left 70 4 0 94281 1196578 = (94281, 1196578) := by decide +kernel
private theorem upper3101ProjectionD11Device39_left : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device39_left root_upper3101ProjectionD11Device39_left cm_upper3101ProjectionD11Device39_left rl_upper3101ProjectionD11Device39_left
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device39_left_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device39_left_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device39_left_2]
  exact upper3101ProjectionD11Device39_left_3
theorem upper3101ProjectionD11Device39_ok : proved 3101 3200 upper3101ProjectionD11Device39 := by
  change skewCheck 3101 3200 229 0 ⟨38,52,15,15,6,2,58⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device39_count upper3101ProjectionD11Device39_rank upper3101ProjectionD11Device39_left upper3101ProjectionD11Device39_right (by decide +kernel)

def upper3101ProjectionD11Device40 : Device := ⟨⟨29,40,11,11,4,0,72⟩, 229, 0⟩
private theorem upper3101ProjectionD11Device40_count : triStatsFast 40 11 11 4 = (1420, 32160, 9650) := by decide +kernel
private theorem upper3101ProjectionD11Device40_rank_0 : triRankChunk 29 11 11 4 41 0 0 = 12350 := by decide +kernel
private theorem upper3101ProjectionD11Device40_rank : triRankFastB 29 40 11 11 4 = 12350 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device40_rank_0
private def cML_upper3101ProjectionD11Device40_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_upper3101ProjectionD11Device40_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_upper3101ProjectionD11Device40_right : cFastB 11 11 4 51 11 11 = 40 := by decide +kernel
private theorem root_upper3101ProjectionD11Device40_right : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device40_right : buildCMid 11 11 4 51 (nmin (40 + 1) 11) 0 = cML_upper3101ProjectionD11Device40_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device40_right : buildRInf 0 40 200 1 = rIL_upper3101ProjectionD11Device40_right := by decide +kernel
private theorem upper3101ProjectionD11Device40_right_0 : pluckerChunk 40 11 11 4 51 0 6 cML_upper3101ProjectionD11Device40_right rIL_upper3101ProjectionD11Device40_right 40 26 36 0 0 = (22731, 122803) := by decide +kernel
private theorem upper3101ProjectionD11Device40_right_1 : pluckerChunk 40 11 11 4 51 0 6 cML_upper3101ProjectionD11Device40_right rIL_upper3101ProjectionD11Device40_right 40 26 10 22731 122803 = (32126, 323562) := by decide +kernel
private theorem upper3101ProjectionD11Device40_right_2 : pluckerChunk 40 11 11 4 51 0 6 cML_upper3101ProjectionD11Device40_right rIL_upper3101ProjectionD11Device40_right 40 10 0 32126 323562 = (32126, 323562) := by decide +kernel
private theorem upper3101ProjectionD11Device40_right : pluckerUGFast 40 11 11 4 51 0 = (32126, 323562) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device40_right root_upper3101ProjectionD11Device40_right cm_upper3101ProjectionD11Device40_right rl_upper3101ProjectionD11Device40_right
  rw [show 11 + 51 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device40_right_0]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device40_right_1]
  exact upper3101ProjectionD11Device40_right_2
private def cML_upper3101ProjectionD11Device40_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_upper3101ProjectionD11Device40_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_upper3101ProjectionD11Device40_left : cFastB 11 11 4 51 11 11 = 40 := by decide +kernel
private theorem root_upper3101ProjectionD11Device40_left : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device40_left : buildCMid 11 11 4 51 (nmin (40 + 1) 11) 0 = cML_upper3101ProjectionD11Device40_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device40_left : buildRInf 0 40 200 1 = rIL_upper3101ProjectionD11Device40_left := by decide +kernel
private theorem upper3101ProjectionD11Device40_left_0 : pluckerChunk 40 11 11 4 51 0 6 cML_upper3101ProjectionD11Device40_left rIL_upper3101ProjectionD11Device40_left 40 26 36 0 0 = (22731, 122803) := by decide +kernel
private theorem upper3101ProjectionD11Device40_left_1 : pluckerChunk 40 11 11 4 51 0 6 cML_upper3101ProjectionD11Device40_left rIL_upper3101ProjectionD11Device40_left 40 26 10 22731 122803 = (32126, 323562) := by decide +kernel
private theorem upper3101ProjectionD11Device40_left_2 : pluckerChunk 40 11 11 4 51 0 6 cML_upper3101ProjectionD11Device40_left rIL_upper3101ProjectionD11Device40_left 40 10 0 32126 323562 = (32126, 323562) := by decide +kernel
private theorem upper3101ProjectionD11Device40_left : pluckerUGFast 40 11 11 4 51 0 = (32126, 323562) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device40_left root_upper3101ProjectionD11Device40_left cm_upper3101ProjectionD11Device40_left rl_upper3101ProjectionD11Device40_left
  rw [show 11 + 51 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device40_left_0]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device40_left_1]
  exact upper3101ProjectionD11Device40_left_2
theorem upper3101ProjectionD11Device40_ok : proved 3101 3200 upper3101ProjectionD11Device40 := by
  change skewCheck 3101 3200 229 0 ⟨29,40,11,11,4,0,72⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device40_count upper3101ProjectionD11Device40_rank upper3101ProjectionD11Device40_left upper3101ProjectionD11Device40_right (by decide +kernel)

def upper3101ProjectionD11Device41 : Device := ⟨⟨27,37,10,10,4,0,168⟩, 139, 0⟩
private theorem upper3101ProjectionD11Device41_count : triStatsFast 37 10 10 4 = (1155, 24150, 7215) := by decide +kernel
private theorem upper3101ProjectionD11Device41_rank_0 : triRankChunk 27 10 10 4 38 0 0 = 9470 := by decide +kernel
private theorem upper3101ProjectionD11Device41_rank : triRankFastB 27 37 10 10 4 = 9470 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device41_rank_0
private def cML_upper3101ProjectionD11Device41_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 29, 32, 34]
private def rIL_upper3101ProjectionD11Device41_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem cMF_upper3101ProjectionD11Device41_right : cFastB 10 10 4 47 10 10 = 35 := by decide +kernel
private theorem root_upper3101ProjectionD11Device41_right : Nat.sqrt 35 = 5 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device41_right : buildCMid 10 10 4 47 (nmin (37 + 1) 10) 0 = cML_upper3101ProjectionD11Device41_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device41_right : buildRInf 0 35 200 1 = rIL_upper3101ProjectionD11Device41_right := by decide +kernel
private theorem upper3101ProjectionD11Device41_right_0 : pluckerChunk 37 10 10 4 47 0 5 cML_upper3101ProjectionD11Device41_right rIL_upper3101ProjectionD11Device41_right 35 26 31 0 0 = (18395, 104737) := by decide +kernel
private theorem upper3101ProjectionD11Device41_right_1 : pluckerChunk 37 10 10 4 47 0 5 cML_upper3101ProjectionD11Device41_right rIL_upper3101ProjectionD11Device41_right 35 26 5 18395 104737 = (24150, 226866) := by decide +kernel
private theorem upper3101ProjectionD11Device41_right_2 : pluckerChunk 37 10 10 4 47 0 5 cML_upper3101ProjectionD11Device41_right rIL_upper3101ProjectionD11Device41_right 35 5 0 24150 226866 = (24150, 226866) := by decide +kernel
private theorem upper3101ProjectionD11Device41_right : pluckerUGFast 37 10 10 4 47 0 = (24150, 226866) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device41_right root_upper3101ProjectionD11Device41_right cm_upper3101ProjectionD11Device41_right rl_upper3101ProjectionD11Device41_right
  rw [show 10 + 47 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device41_right_0]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device41_right_1]
  exact upper3101ProjectionD11Device41_right_2
private def cML_upper3101ProjectionD11Device41_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 29, 32, 34]
private def rIL_upper3101ProjectionD11Device41_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem cMF_upper3101ProjectionD11Device41_left : cFastB 10 10 4 47 10 10 = 35 := by decide +kernel
private theorem root_upper3101ProjectionD11Device41_left : Nat.sqrt 35 = 5 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device41_left : buildCMid 10 10 4 47 (nmin (37 + 1) 10) 0 = cML_upper3101ProjectionD11Device41_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device41_left : buildRInf 0 35 200 1 = rIL_upper3101ProjectionD11Device41_left := by decide +kernel
private theorem upper3101ProjectionD11Device41_left_0 : pluckerChunk 37 10 10 4 47 0 5 cML_upper3101ProjectionD11Device41_left rIL_upper3101ProjectionD11Device41_left 35 26 31 0 0 = (18395, 104737) := by decide +kernel
private theorem upper3101ProjectionD11Device41_left_1 : pluckerChunk 37 10 10 4 47 0 5 cML_upper3101ProjectionD11Device41_left rIL_upper3101ProjectionD11Device41_left 35 26 5 18395 104737 = (24150, 226866) := by decide +kernel
private theorem upper3101ProjectionD11Device41_left_2 : pluckerChunk 37 10 10 4 47 0 5 cML_upper3101ProjectionD11Device41_left rIL_upper3101ProjectionD11Device41_left 35 5 0 24150 226866 = (24150, 226866) := by decide +kernel
private theorem upper3101ProjectionD11Device41_left : pluckerUGFast 37 10 10 4 47 0 = (24150, 226866) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device41_left root_upper3101ProjectionD11Device41_left cm_upper3101ProjectionD11Device41_left rl_upper3101ProjectionD11Device41_left
  rw [show 10 + 47 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device41_left_0]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device41_left_1]
  exact upper3101ProjectionD11Device41_left_2
theorem upper3101ProjectionD11Device41_ok : proved 3101 3200 upper3101ProjectionD11Device41 := by
  change skewCheck 3101 3200 139 0 ⟨27,37,10,10,4,0,168⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device41_count upper3101ProjectionD11Device41_rank upper3101ProjectionD11Device41_left upper3101ProjectionD11Device41_right (by decide +kernel)

def upper3101ProjectionD11Device42 : Device := ⟨⟨54,74,21,21,8,14,190⟩, 229, 0⟩
private theorem upper3101ProjectionD11Device42_count : triStatsFast 74 21 21 8 = (8127, 341922, 107214) := by decide +kernel
private theorem upper3101ProjectionD11Device42_rank_0 : triRankChunk 54 21 21 8 70 5 0 = 128526 := by decide +kernel
private theorem upper3101ProjectionD11Device42_rank_1 : triRankChunk 54 21 21 8 5 0 128526 = 130311 := by decide +kernel
private theorem upper3101ProjectionD11Device42_rank : triRankFastB 54 74 21 21 8 = 130311 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device42_rank_0]
  exact upper3101ProjectionD11Device42_rank_1
private def cML_upper3101ProjectionD11Device42_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_upper3101ProjectionD11Device42_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem cMF_upper3101ProjectionD11Device42_right : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_upper3101ProjectionD11Device42_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device42_right : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_upper3101ProjectionD11Device42_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device42_right : buildRInf 14 126 200 1 = rIL_upper3101ProjectionD11Device42_right := by decide +kernel
private theorem upper3101ProjectionD11Device42_right_0 : pluckerChunk 74 21 21 8 95 14 11 cML_upper3101ProjectionD11Device42_right rIL_upper3101ProjectionD11Device42_right 126 26 90 0 0 = (76453, 1344513) := by decide +kernel
private theorem upper3101ProjectionD11Device42_right_1 : pluckerChunk 74 21 21 8 95 14 11 cML_upper3101ProjectionD11Device42_right rIL_upper3101ProjectionD11Device42_right 126 26 64 76453 1344513 = (173485, 4566576) := by decide +kernel
private theorem upper3101ProjectionD11Device42_right_2 : pluckerChunk 74 21 21 8 95 14 11 cML_upper3101ProjectionD11Device42_right rIL_upper3101ProjectionD11Device42_right 126 26 38 173485 4566576 = (191461, 5546578) := by decide +kernel
private theorem upper3101ProjectionD11Device42_right_3 : pluckerChunk 74 21 21 8 95 14 11 cML_upper3101ProjectionD11Device42_right rIL_upper3101ProjectionD11Device42_right 126 26 12 191461 5546578 = (191461, 5546578) := by decide +kernel
private theorem upper3101ProjectionD11Device42_right_4 : pluckerChunk 74 21 21 8 95 14 11 cML_upper3101ProjectionD11Device42_right rIL_upper3101ProjectionD11Device42_right 126 12 0 191461 5546578 = (191461, 5546578) := by decide +kernel
private theorem upper3101ProjectionD11Device42_right : pluckerUGFast 74 21 21 8 95 14 = (191461, 5546578) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device42_right root_upper3101ProjectionD11Device42_right cm_upper3101ProjectionD11Device42_right rl_upper3101ProjectionD11Device42_right
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device42_right_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device42_right_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device42_right_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device42_right_3]
  exact upper3101ProjectionD11Device42_right_4
private def cML_upper3101ProjectionD11Device42_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_upper3101ProjectionD11Device42_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_upper3101ProjectionD11Device42_left : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_upper3101ProjectionD11Device42_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device42_left : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_upper3101ProjectionD11Device42_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device42_left : buildRInf 0 126 200 1 = rIL_upper3101ProjectionD11Device42_left := by decide +kernel
private theorem upper3101ProjectionD11Device42_left_0 : pluckerChunk 74 21 21 8 95 0 11 cML_upper3101ProjectionD11Device42_left rIL_upper3101ProjectionD11Device42_left 126 26 90 0 0 = (99223, 309542) := by decide +kernel
private theorem upper3101ProjectionD11Device42_left_1 : pluckerChunk 74 21 21 8 95 0 11 cML_upper3101ProjectionD11Device42_left rIL_upper3101ProjectionD11Device42_left 126 26 64 99223 309542 = (258133, 2692183) := by decide +kernel
private theorem upper3101ProjectionD11Device42_left_2 : pluckerChunk 74 21 21 8 95 0 11 cML_upper3101ProjectionD11Device42_left rIL_upper3101ProjectionD11Device42_left 126 26 38 258133 2692183 = (333466, 5626685) := by decide +kernel
private theorem upper3101ProjectionD11Device42_left_3 : pluckerChunk 74 21 21 8 95 0 11 cML_upper3101ProjectionD11Device42_left rIL_upper3101ProjectionD11Device42_left 126 26 12 333466 5626685 = (341491, 6099219) := by decide +kernel
private theorem upper3101ProjectionD11Device42_left_4 : pluckerChunk 74 21 21 8 95 0 11 cML_upper3101ProjectionD11Device42_left rIL_upper3101ProjectionD11Device42_left 126 12 0 341491 6099219 = (341491, 6099219) := by decide +kernel
private theorem upper3101ProjectionD11Device42_left : pluckerUGFast 74 21 21 8 95 0 = (341491, 6099219) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device42_left root_upper3101ProjectionD11Device42_left cm_upper3101ProjectionD11Device42_left rl_upper3101ProjectionD11Device42_left
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device42_left_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device42_left_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device42_left_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device42_left_3]
  exact upper3101ProjectionD11Device42_left_4
theorem upper3101ProjectionD11Device42_ok : proved 3101 3200 upper3101ProjectionD11Device42 := by
  change skewCheck 3101 3200 229 0 ⟨54,74,21,21,8,14,190⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device42_count upper3101ProjectionD11Device42_rank upper3101ProjectionD11Device42_left upper3101ProjectionD11Device42_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper3101ProjectionD11Device43 : Device := ⟨⟨33,45,12,12,4,0,58⟩, 229, 0⟩
private theorem upper3101ProjectionD11Device43_count : triStatsFast 45 12 12 4 = (1800, 45705, 13210) := by decide +kernel
private theorem upper3101ProjectionD11Device43_rank_0 : triRankChunk 33 12 12 4 46 0 0 = 18115 := by decide +kernel
private theorem upper3101ProjectionD11Device43_rank : triRankFastB 33 45 12 12 4 = 18115 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device43_rank_0
private def cML_upper3101ProjectionD11Device43_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_upper3101ProjectionD11Device43_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_upper3101ProjectionD11Device43_right : cFastB 12 12 4 57 12 12 = 45 := by decide +kernel
private theorem root_upper3101ProjectionD11Device43_right : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device43_right : buildCMid 12 12 4 57 (nmin (45 + 1) 12) 0 = cML_upper3101ProjectionD11Device43_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device43_right : buildRInf 0 45 200 1 = rIL_upper3101ProjectionD11Device43_right := by decide +kernel
private theorem upper3101ProjectionD11Device43_right_0 : pluckerChunk 45 12 12 4 57 0 6 cML_upper3101ProjectionD11Device43_right rIL_upper3101ProjectionD11Device43_right 45 26 43 0 0 = (28983, 149259) := by decide +kernel
private theorem upper3101ProjectionD11Device43_right_1 : pluckerChunk 45 12 12 4 57 0 6 cML_upper3101ProjectionD11Device43_right rIL_upper3101ProjectionD11Device43_right 45 26 17 28983 149259 = (45430, 511318) := by decide +kernel
private theorem upper3101ProjectionD11Device43_right_2 : pluckerChunk 45 12 12 4 57 0 6 cML_upper3101ProjectionD11Device43_right rIL_upper3101ProjectionD11Device43_right 45 17 0 45430 511318 = (45591, 517846) := by decide +kernel
private theorem upper3101ProjectionD11Device43_right : pluckerUGFast 45 12 12 4 57 0 = (45591, 517846) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device43_right root_upper3101ProjectionD11Device43_right cm_upper3101ProjectionD11Device43_right rl_upper3101ProjectionD11Device43_right
  rw [show 12 + 57 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device43_right_0]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device43_right_1]
  exact upper3101ProjectionD11Device43_right_2
private def cML_upper3101ProjectionD11Device43_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_upper3101ProjectionD11Device43_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_upper3101ProjectionD11Device43_left : cFastB 12 12 4 57 12 12 = 45 := by decide +kernel
private theorem root_upper3101ProjectionD11Device43_left : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device43_left : buildCMid 12 12 4 57 (nmin (45 + 1) 12) 0 = cML_upper3101ProjectionD11Device43_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device43_left : buildRInf 0 45 200 1 = rIL_upper3101ProjectionD11Device43_left := by decide +kernel
private theorem upper3101ProjectionD11Device43_left_0 : pluckerChunk 45 12 12 4 57 0 6 cML_upper3101ProjectionD11Device43_left rIL_upper3101ProjectionD11Device43_left 45 26 43 0 0 = (28983, 149259) := by decide +kernel
private theorem upper3101ProjectionD11Device43_left_1 : pluckerChunk 45 12 12 4 57 0 6 cML_upper3101ProjectionD11Device43_left rIL_upper3101ProjectionD11Device43_left 45 26 17 28983 149259 = (45430, 511318) := by decide +kernel
private theorem upper3101ProjectionD11Device43_left_2 : pluckerChunk 45 12 12 4 57 0 6 cML_upper3101ProjectionD11Device43_left rIL_upper3101ProjectionD11Device43_left 45 17 0 45430 511318 = (45591, 517846) := by decide +kernel
private theorem upper3101ProjectionD11Device43_left : pluckerUGFast 45 12 12 4 57 0 = (45591, 517846) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device43_left root_upper3101ProjectionD11Device43_left cm_upper3101ProjectionD11Device43_left rl_upper3101ProjectionD11Device43_left
  rw [show 12 + 57 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device43_left_0]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device43_left_1]
  exact upper3101ProjectionD11Device43_left_2
theorem upper3101ProjectionD11Device43_ok : proved 3101 3200 upper3101ProjectionD11Device43 := by
  change skewCheck 3101 3200 229 0 ⟨33,45,12,12,4,0,58⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device43_count upper3101ProjectionD11Device43_rank upper3101ProjectionD11Device43_left upper3101ProjectionD11Device43_right (by decide +kernel)

def upper3101ProjectionD11Device44 : Device := ⟨⟨41,56,17,17,7,8,258⟩, 229, 0⟩
private theorem upper3101ProjectionD11Device44_count : triStatsFast 56 17 17 7 = (4268, 136972, 45800) := by decide +kernel
private theorem upper3101ProjectionD11Device44_rank_0 : triRankChunk 41 17 17 7 57 0 0 = 51847 := by decide +kernel
private theorem upper3101ProjectionD11Device44_rank : triRankFastB 41 56 17 17 7 = 51847 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device44_rank_0
private def cML_upper3101ProjectionD11Device44_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_upper3101ProjectionD11Device44_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74]
private theorem cMF_upper3101ProjectionD11Device44_right : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem root_upper3101ProjectionD11Device44_right : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device44_right : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_upper3101ProjectionD11Device44_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device44_right : buildRInf 8 88 200 1 = rIL_upper3101ProjectionD11Device44_right := by decide +kernel
private theorem upper3101ProjectionD11Device44_right_0 : pluckerChunk 56 17 17 7 73 8 9 cML_upper3101ProjectionD11Device44_right rIL_upper3101ProjectionD11Device44_right 88 26 64 0 0 = (48183, 609715) := by decide +kernel
private theorem upper3101ProjectionD11Device44_right_1 : pluckerChunk 56 17 17 7 73 8 9 cML_upper3101ProjectionD11Device44_right rIL_upper3101ProjectionD11Device44_right 88 26 38 48183 609715 = (85301, 1689062) := by decide +kernel
private theorem upper3101ProjectionD11Device44_right_2 : pluckerChunk 56 17 17 7 73 8 9 cML_upper3101ProjectionD11Device44_right rIL_upper3101ProjectionD11Device44_right 88 26 12 85301 1689062 = (86024, 1724215) := by decide +kernel
private theorem upper3101ProjectionD11Device44_right_3 : pluckerChunk 56 17 17 7 73 8 9 cML_upper3101ProjectionD11Device44_right rIL_upper3101ProjectionD11Device44_right 88 12 0 86024 1724215 = (86024, 1724215) := by decide +kernel
private theorem upper3101ProjectionD11Device44_right : pluckerUGFast 56 17 17 7 73 8 = (86024, 1724215) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device44_right root_upper3101ProjectionD11Device44_right cm_upper3101ProjectionD11Device44_right rl_upper3101ProjectionD11Device44_right
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device44_right_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device44_right_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device44_right_2]
  exact upper3101ProjectionD11Device44_right_3
private def cML_upper3101ProjectionD11Device44_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_upper3101ProjectionD11Device44_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_upper3101ProjectionD11Device44_left : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem root_upper3101ProjectionD11Device44_left : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device44_left : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_upper3101ProjectionD11Device44_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device44_left : buildRInf 0 88 200 1 = rIL_upper3101ProjectionD11Device44_left := by decide +kernel
private theorem upper3101ProjectionD11Device44_left_0 : pluckerChunk 56 17 17 7 73 0 9 cML_upper3101ProjectionD11Device44_left rIL_upper3101ProjectionD11Device44_left 88 26 64 0 0 = (60306, 219151) := by decide +kernel
private theorem upper3101ProjectionD11Device44_left_1 : pluckerChunk 56 17 17 7 73 0 9 cML_upper3101ProjectionD11Device44_left rIL_upper3101ProjectionD11Device44_left 88 26 38 60306 219151 = (125462, 1393350) := by decide +kernel
private theorem upper3101ProjectionD11Device44_left_2 : pluckerChunk 56 17 17 7 73 0 9 cML_upper3101ProjectionD11Device44_left rIL_upper3101ProjectionD11Device44_left 88 26 12 125462 1393350 = (136925, 1836410) := by decide +kernel
private theorem upper3101ProjectionD11Device44_left_3 : pluckerChunk 56 17 17 7 73 0 9 cML_upper3101ProjectionD11Device44_left rIL_upper3101ProjectionD11Device44_left 88 12 0 136925 1836410 = (136925, 1836410) := by decide +kernel
private theorem upper3101ProjectionD11Device44_left : pluckerUGFast 56 17 17 7 73 0 = (136925, 1836410) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device44_left root_upper3101ProjectionD11Device44_left cm_upper3101ProjectionD11Device44_left rl_upper3101ProjectionD11Device44_left
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device44_left_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device44_left_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device44_left_2]
  exact upper3101ProjectionD11Device44_left_3
theorem upper3101ProjectionD11Device44_ok : proved 3101 3200 upper3101ProjectionD11Device44 := by
  change skewCheck 3101 3200 229 0 ⟨41,56,17,17,7,8,258⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device44_count upper3101ProjectionD11Device44_rank upper3101ProjectionD11Device44_left upper3101ProjectionD11Device44_right (by decide +kernel)

def upper3101ProjectionD11Device45 : Device := ⟨⟨36,49,14,14,5,4,249⟩, 229, 0⟩
private theorem upper3101ProjectionD11Device45_count : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem upper3101ProjectionD11Device45_rank_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem upper3101ProjectionD11Device45_rank : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device45_rank_0
private def cML_upper3101ProjectionD11Device45_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_upper3101ProjectionD11Device45_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51]
private theorem cMF_upper3101ProjectionD11Device45_right : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_upper3101ProjectionD11Device45_right : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device45_right : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_upper3101ProjectionD11Device45_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device45_right : buildRInf 4 60 200 1 = rIL_upper3101ProjectionD11Device45_right := by decide +kernel
private theorem upper3101ProjectionD11Device45_right_0 : pluckerChunk 49 14 14 5 63 4 7 cML_upper3101ProjectionD11Device45_right rIL_upper3101ProjectionD11Device45_right 60 26 51 0 0 = (34466, 329170) := by decide +kernel
private theorem upper3101ProjectionD11Device45_right_1 : pluckerChunk 49 14 14 5 63 4 7 cML_upper3101ProjectionD11Device45_right rIL_upper3101ProjectionD11Device45_right 60 26 25 34466 329170 = (53725, 839142) := by decide +kernel
private theorem upper3101ProjectionD11Device45_right_2 : pluckerChunk 49 14 14 5 63 4 7 cML_upper3101ProjectionD11Device45_right rIL_upper3101ProjectionD11Device45_right 60 25 0 53725 839142 = (53761, 840811) := by decide +kernel
private theorem upper3101ProjectionD11Device45_right : pluckerUGFast 49 14 14 5 63 4 = (53761, 840811) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device45_right root_upper3101ProjectionD11Device45_right cm_upper3101ProjectionD11Device45_right rl_upper3101ProjectionD11Device45_right
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device45_right_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device45_right_1]
  exact upper3101ProjectionD11Device45_right_2
private def cML_upper3101ProjectionD11Device45_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_upper3101ProjectionD11Device45_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_upper3101ProjectionD11Device45_left : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_upper3101ProjectionD11Device45_left : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device45_left : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_upper3101ProjectionD11Device45_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device45_left : buildRInf 0 60 200 1 = rIL_upper3101ProjectionD11Device45_left := by decide +kernel
private theorem upper3101ProjectionD11Device45_left_0 : pluckerChunk 49 14 14 5 63 0 7 cML_upper3101ProjectionD11Device45_left rIL_upper3101ProjectionD11Device45_left 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem upper3101ProjectionD11Device45_left_1 : pluckerChunk 49 14 14 5 63 0 7 cML_upper3101ProjectionD11Device45_left rIL_upper3101ProjectionD11Device45_left 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem upper3101ProjectionD11Device45_left_2 : pluckerChunk 49 14 14 5 63 0 7 cML_upper3101ProjectionD11Device45_left rIL_upper3101ProjectionD11Device45_left 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem upper3101ProjectionD11Device45_left : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device45_left root_upper3101ProjectionD11Device45_left cm_upper3101ProjectionD11Device45_left rl_upper3101ProjectionD11Device45_left
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device45_left_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device45_left_1]
  exact upper3101ProjectionD11Device45_left_2
theorem upper3101ProjectionD11Device45_ok : proved 3101 3200 upper3101ProjectionD11Device45 := by
  change skewCheck 3101 3200 229 0 ⟨36,49,14,14,5,4,249⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device45_count upper3101ProjectionD11Device45_rank upper3101ProjectionD11Device45_left upper3101ProjectionD11Device45_right (by decide +kernel)

def upper3101ProjectionD11Device46 : Device := ⟨⟨60,82,24,24,9,16,120⟩, 319, 0⟩
private theorem upper3101ProjectionD11Device46_count : triStatsFast 82 24 24 9 = (11360, 531560, 171005) := by decide +kernel
private theorem upper3101ProjectionD11Device46_rank_0 : triRankChunk 60 24 24 9 70 13 0 = 179054 := by decide +kernel
private theorem upper3101ProjectionD11Device46_rank_1 : triRankChunk 60 24 24 9 13 0 179054 = 201774 := by decide +kernel
private theorem upper3101ProjectionD11Device46_rank : triRankFastB 60 82 24 24 9 = 201774 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device46_rank_0]
  exact upper3101ProjectionD11Device46_rank_1
private def cML_upper3101ProjectionD11Device46_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_upper3101ProjectionD11Device46_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem cMF_upper3101ProjectionD11Device46_right : cFastB 24 24 9 106 24 24 = 160 := by decide +kernel
private theorem root_upper3101ProjectionD11Device46_right : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device46_right : buildCMid 24 24 9 106 (nmin (82 + 1) 24) 0 = cML_upper3101ProjectionD11Device46_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device46_right : buildRInf 16 160 200 1 = rIL_upper3101ProjectionD11Device46_right := by decide +kernel
private theorem upper3101ProjectionD11Device46_right_0 : pluckerChunk 82 24 24 9 106 16 12 cML_upper3101ProjectionD11Device46_right rIL_upper3101ProjectionD11Device46_right 160 26 104 0 0 = (92352, 1757921) := by decide +kernel
private theorem upper3101ProjectionD11Device46_right_1 : pluckerChunk 82 24 24 9 106 16 12 cML_upper3101ProjectionD11Device46_right rIL_upper3101ProjectionD11Device46_right 160 26 78 92352 1757921 = (245154, 6796201) := by decide +kernel
private theorem upper3101ProjectionD11Device46_right_2 : pluckerChunk 82 24 24 9 106 16 12 cML_upper3101ProjectionD11Device46_right rIL_upper3101ProjectionD11Device46_right 160 26 52 245154 6796201 = (291092, 9376271) := by decide +kernel
private theorem upper3101ProjectionD11Device46_right_3 : pluckerChunk 82 24 24 9 106 16 12 cML_upper3101ProjectionD11Device46_right rIL_upper3101ProjectionD11Device46_right 160 26 26 291092 9376271 = (291151, 9380912) := by decide +kernel
private theorem upper3101ProjectionD11Device46_right_4 : pluckerChunk 82 24 24 9 106 16 12 cML_upper3101ProjectionD11Device46_right rIL_upper3101ProjectionD11Device46_right 160 26 0 291151 9380912 = (291151, 9380912) := by decide +kernel
private theorem upper3101ProjectionD11Device46_right : pluckerUGFast 82 24 24 9 106 16 = (291151, 9380912) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device46_right root_upper3101ProjectionD11Device46_right cm_upper3101ProjectionD11Device46_right rl_upper3101ProjectionD11Device46_right
  rw [show 24 + 106 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device46_right_0]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device46_right_1]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device46_right_2]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device46_right_3]
  exact upper3101ProjectionD11Device46_right_4
private def cML_upper3101ProjectionD11Device46_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_upper3101ProjectionD11Device46_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156]
private theorem cMF_upper3101ProjectionD11Device46_left : cFastB 24 24 9 106 24 24 = 160 := by decide +kernel
private theorem root_upper3101ProjectionD11Device46_left : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device46_left : buildCMid 24 24 9 106 (nmin (82 + 1) 24) 0 = cML_upper3101ProjectionD11Device46_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device46_left : buildRInf 0 160 200 1 = rIL_upper3101ProjectionD11Device46_left := by decide +kernel
private theorem upper3101ProjectionD11Device46_left_0 : pluckerChunk 82 24 24 9 106 0 12 cML_upper3101ProjectionD11Device46_left rIL_upper3101ProjectionD11Device46_left 160 26 104 0 0 = (119490, 349374) := by decide +kernel
private theorem upper3101ProjectionD11Device46_left_1 : pluckerChunk 82 24 24 9 106 0 12 cML_upper3101ProjectionD11Device46_left rIL_upper3101ProjectionD11Device46_left 160 26 78 119490 349374 = (359411, 3390102) := by decide +kernel
private theorem upper3101ProjectionD11Device46_left_2 : pluckerChunk 82 24 24 9 106 0 12 cML_upper3101ProjectionD11Device46_left rIL_upper3101ProjectionD11Device46_left 160 26 52 359411 3390102 = (496223, 8357350) := by decide +kernel
private theorem upper3101ProjectionD11Device46_left_3 : pluckerChunk 82 24 24 9 106 0 12 cML_upper3101ProjectionD11Device46_left rIL_upper3101ProjectionD11Device46_left 160 26 26 496223 8357350 = (530661, 10372930) := by decide +kernel
private theorem upper3101ProjectionD11Device46_left_4 : pluckerChunk 82 24 24 9 106 0 12 cML_upper3101ProjectionD11Device46_left rIL_upper3101ProjectionD11Device46_left 160 26 0 530661 10372930 = (530685, 10374846) := by decide +kernel
private theorem upper3101ProjectionD11Device46_left : pluckerUGFast 82 24 24 9 106 0 = (530685, 10374846) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device46_left root_upper3101ProjectionD11Device46_left cm_upper3101ProjectionD11Device46_left rl_upper3101ProjectionD11Device46_left
  rw [show 24 + 106 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device46_left_0]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device46_left_1]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device46_left_2]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device46_left_3]
  exact upper3101ProjectionD11Device46_left_4
theorem upper3101ProjectionD11Device46_ok : proved 3101 3200 upper3101ProjectionD11Device46 := by
  change skewCheck 3101 3200 319 0 ⟨60,82,24,24,9,16,120⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device46_count upper3101ProjectionD11Device46_rank upper3101ProjectionD11Device46_left upper3101ProjectionD11Device46_right (by decide +kernel)

def upper3101ProjectionD11Device47 : Device := ⟨⟨106,144,46,46,20,30,114⟩, 211, 0⟩
private theorem upper3101ProjectionD11Device47_count : triStatsFast 144 46 46 20 = (69174, 5748435, 2039674) := by decide +kernel
private theorem upper3101ProjectionD11Device47_rank_0 : triRankChunk 106 46 46 20 70 75 0 = 415908 := by decide +kernel
private theorem upper3101ProjectionD11Device47_rank_1 : triRankChunk 106 46 46 20 70 5 415908 = 2136232 := by decide +kernel
private theorem upper3101ProjectionD11Device47_rank_2 : triRankChunk 106 46 46 20 5 0 2136232 = 2139837 := by decide +kernel
private theorem upper3101ProjectionD11Device47_rank : triRankFastB 106 144 46 46 20 = 2139837 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 70 + 75 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device47_rank_0]
  rw [show 75 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device47_rank_1]
  exact upper3101ProjectionD11Device47_rank_2
private def cML_upper3101ProjectionD11Device47_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_upper3101ProjectionD11Device47_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem cMF_upper3101ProjectionD11Device47_right : cFastB 46 46 20 190 46 46 = 567 := by decide +kernel
private theorem root_upper3101ProjectionD11Device47_right : Nat.sqrt 567 = 23 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device47_right : buildCMid 46 46 20 190 (nmin (144 + 1) 46) 0 = cML_upper3101ProjectionD11Device47_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device47_right : buildRInf 30 567 200 1 = rIL_upper3101ProjectionD11Device47_right := by decide +kernel
private theorem upper3101ProjectionD11Device47_right_0 : pluckerChunk 144 46 46 20 190 30 23 cML_upper3101ProjectionD11Device47_right rIL_upper3101ProjectionD11Device47_right 567 26 210 0 0 = (177863, 5841205) := by decide +kernel
private theorem upper3101ProjectionD11Device47_right_1 : pluckerChunk 144 46 46 20 190 30 23 cML_upper3101ProjectionD11Device47_right rIL_upper3101ProjectionD11Device47_right 567 26 184 177863 5841205 = (1118654, 39912344) := by decide +kernel
private theorem upper3101ProjectionD11Device47_right_2 : pluckerChunk 144 46 46 20 190 30 23 cML_upper3101ProjectionD11Device47_right rIL_upper3101ProjectionD11Device47_right 567 26 158 1118654 39912344 = (2111191, 93753313) := by decide +kernel
private theorem upper3101ProjectionD11Device47_right_3 : pluckerChunk 144 46 46 20 190 30 23 cML_upper3101ProjectionD11Device47_right rIL_upper3101ProjectionD11Device47_right 567 26 132 2111191 93753313 = (2720436, 142478990) := by decide +kernel
private theorem upper3101ProjectionD11Device47_right_4 : pluckerChunk 144 46 46 20 190 30 23 cML_upper3101ProjectionD11Device47_right rIL_upper3101ProjectionD11Device47_right 567 26 106 2720436 142478990 = (2950485, 166605871) := by decide +kernel
private theorem upper3101ProjectionD11Device47_right_5 : pluckerChunk 144 46 46 20 190 30 23 cML_upper3101ProjectionD11Device47_right rIL_upper3101ProjectionD11Device47_right 567 26 80 2950485 166605871 = (2959815, 167801326) := by decide +kernel
private theorem upper3101ProjectionD11Device47_right_6 : pluckerChunk 144 46 46 20 190 30 23 cML_upper3101ProjectionD11Device47_right rIL_upper3101ProjectionD11Device47_right 567 26 54 2959815 167801326 = (2959815, 167801326) := by decide +kernel
private theorem upper3101ProjectionD11Device47_right_7 : pluckerChunk 144 46 46 20 190 30 23 cML_upper3101ProjectionD11Device47_right rIL_upper3101ProjectionD11Device47_right 567 26 28 2959815 167801326 = (2959815, 167801326) := by decide +kernel
private theorem upper3101ProjectionD11Device47_right_8 : pluckerChunk 144 46 46 20 190 30 23 cML_upper3101ProjectionD11Device47_right rIL_upper3101ProjectionD11Device47_right 567 26 2 2959815 167801326 = (2959815, 167801326) := by decide +kernel
private theorem upper3101ProjectionD11Device47_right_9 : pluckerChunk 144 46 46 20 190 30 23 cML_upper3101ProjectionD11Device47_right rIL_upper3101ProjectionD11Device47_right 567 2 0 2959815 167801326 = (2959815, 167801326) := by decide +kernel
private theorem upper3101ProjectionD11Device47_right : pluckerUGFast 144 46 46 20 190 30 = (2959815, 167801326) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device47_right root_upper3101ProjectionD11Device47_right cm_upper3101ProjectionD11Device47_right rl_upper3101ProjectionD11Device47_right
  rw [show 46 + 190 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device47_right_0]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device47_right_1]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device47_right_2]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device47_right_3]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device47_right_4]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device47_right_5]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device47_right_6]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device47_right_7]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device47_right_8]
  exact upper3101ProjectionD11Device47_right_9
private def cML_upper3101ProjectionD11Device47_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_upper3101ProjectionD11Device47_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552]
private theorem cMF_upper3101ProjectionD11Device47_left : cFastB 46 46 20 190 46 46 = 567 := by decide +kernel
private theorem root_upper3101ProjectionD11Device47_left : Nat.sqrt 567 = 23 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device47_left : buildCMid 46 46 20 190 (nmin (144 + 1) 46) 0 = cML_upper3101ProjectionD11Device47_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device47_left : buildRInf 0 567 200 1 = rIL_upper3101ProjectionD11Device47_left := by decide +kernel
private theorem upper3101ProjectionD11Device47_left_0 : pluckerChunk 144 46 46 20 190 0 23 cML_upper3101ProjectionD11Device47_left rIL_upper3101ProjectionD11Device47_left 567 26 210 0 0 = (229733, 651265) := by decide +kernel
private theorem upper3101ProjectionD11Device47_left_1 : pluckerChunk 144 46 46 20 190 0 23 cML_upper3101ProjectionD11Device47_left rIL_upper3101ProjectionD11Device47_left 567 26 184 229733 651265 = (1493996, 7798183) := by decide +kernel
private theorem upper3101ProjectionD11Device47_left_2 : pluckerChunk 144 46 46 20 190 0 23 cML_upper3101ProjectionD11Device47_left rIL_upper3101ProjectionD11Device47_left 567 26 158 1493996 7798183 = (3057969, 32411781) := by decide +kernel
private theorem upper3101ProjectionD11Device47_left_3 : pluckerChunk 144 46 46 20 190 0 23 cML_upper3101ProjectionD11Device47_left rIL_upper3101ProjectionD11Device47_left 567 26 132 3057969 32411781 = (4291738, 78667900) := by decide +kernel
private theorem upper3101ProjectionD11Device47_left_4 : pluckerChunk 144 46 46 20 190 0 23 cML_upper3101ProjectionD11Device47_left rIL_upper3101ProjectionD11Device47_left 567 26 106 4291738 78667900 = (5143251, 132326531) := by decide +kernel
private theorem upper3101ProjectionD11Device47_left_5 : pluckerChunk 144 46 46 20 190 0 23 cML_upper3101ProjectionD11Device47_left rIL_upper3101ProjectionD11Device47_left 567 26 80 5143251 132326531 = (5612053, 173596444) := by decide +kernel
private theorem upper3101ProjectionD11Device47_left_6 : pluckerChunk 144 46 46 20 190 0 23 cML_upper3101ProjectionD11Device47_left rIL_upper3101ProjectionD11Device47_left 567 26 54 5612053 173596444 = (5744471, 188329537) := by decide +kernel
private theorem upper3101ProjectionD11Device47_left_7 : pluckerChunk 144 46 46 20 190 0 23 cML_upper3101ProjectionD11Device47_left rIL_upper3101ProjectionD11Device47_left 567 26 28 5744471 188329537 = (5746897, 188652840) := by decide +kernel
private theorem upper3101ProjectionD11Device47_left_8 : pluckerChunk 144 46 46 20 190 0 23 cML_upper3101ProjectionD11Device47_left rIL_upper3101ProjectionD11Device47_left 567 26 2 5746897 188652840 = (5746897, 188652840) := by decide +kernel
private theorem upper3101ProjectionD11Device47_left_9 : pluckerChunk 144 46 46 20 190 0 23 cML_upper3101ProjectionD11Device47_left rIL_upper3101ProjectionD11Device47_left 567 2 0 5746897 188652840 = (5746897, 188652840) := by decide +kernel
private theorem upper3101ProjectionD11Device47_left : pluckerUGFast 144 46 46 20 190 0 = (5746897, 188652840) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device47_left root_upper3101ProjectionD11Device47_left cm_upper3101ProjectionD11Device47_left rl_upper3101ProjectionD11Device47_left
  rw [show 46 + 190 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device47_left_0]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device47_left_1]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device47_left_2]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device47_left_3]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device47_left_4]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device47_left_5]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device47_left_6]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device47_left_7]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device47_left_8]
  exact upper3101ProjectionD11Device47_left_9
theorem upper3101ProjectionD11Device47_ok : proved 3101 3200 upper3101ProjectionD11Device47 := by
  change skewCheck 3101 3200 211 0 ⟨106,144,46,46,20,30,114⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device47_count upper3101ProjectionD11Device47_rank upper3101ProjectionD11Device47_left upper3101ProjectionD11Device47_right (by decide +kernel)

def upper3101ProjectionD11Device48 : Device := ⟨⟨68,93,29,29,12,12,64⟩, 319, 0⟩
private theorem upper3101ProjectionD11Device48_count : triStatsFast 93 29 29 12 = (18603, 995124, 342849) := by decide +kernel
private theorem upper3101ProjectionD11Device48_rank_0 : triRankChunk 68 29 29 12 70 24 0 = 253480 := by decide +kernel
private theorem upper3101ProjectionD11Device48_rank_1 : triRankChunk 68 29 29 12 24 0 253480 = 369255 := by decide +kernel
private theorem upper3101ProjectionD11Device48_rank : triRankFastB 68 93 29 29 12 = 369255 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device48_rank_0]
  exact upper3101ProjectionD11Device48_rank_1
private def cML_upper3101ProjectionD11Device48_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_upper3101ProjectionD11Device48_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228]
private theorem cMF_upper3101ProjectionD11Device48_right : cFastB 29 29 12 122 29 29 = 234 := by decide +kernel
private theorem root_upper3101ProjectionD11Device48_right : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device48_right : buildCMid 29 29 12 122 (nmin (93 + 1) 29) 0 = cML_upper3101ProjectionD11Device48_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device48_right : buildRInf 12 234 200 1 = rIL_upper3101ProjectionD11Device48_right := by decide +kernel
private theorem upper3101ProjectionD11Device48_right_0 : pluckerChunk 93 29 29 12 122 12 15 cML_upper3101ProjectionD11Device48_right rIL_upper3101ProjectionD11Device48_right 234 26 125 0 0 = (120806, 1794442) := by decide +kernel
private theorem upper3101ProjectionD11Device48_right_1 : pluckerChunk 93 29 29 12 122 12 15 cML_upper3101ProjectionD11Device48_right rIL_upper3101ProjectionD11Device48_right 234 26 99 120806 1794442 = (443047, 9907711) := by decide +kernel
private theorem upper3101ProjectionD11Device48_right_2 : pluckerChunk 93 29 29 12 122 12 15 cML_upper3101ProjectionD11Device48_right rIL_upper3101ProjectionD11Device48_right 234 26 73 443047 9907711 = (612671, 18389054) := by decide +kernel
private theorem upper3101ProjectionD11Device48_right_3 : pluckerChunk 93 29 29 12 122 12 15 cML_upper3101ProjectionD11Device48_right rIL_upper3101ProjectionD11Device48_right 234 26 47 612671 18389054 = (640722, 20398083) := by decide +kernel
private theorem upper3101ProjectionD11Device48_right_4 : pluckerChunk 93 29 29 12 122 12 15 cML_upper3101ProjectionD11Device48_right rIL_upper3101ProjectionD11Device48_right 234 26 21 640722 20398083 = (640722, 20398083) := by decide +kernel
private theorem upper3101ProjectionD11Device48_right_5 : pluckerChunk 93 29 29 12 122 12 15 cML_upper3101ProjectionD11Device48_right rIL_upper3101ProjectionD11Device48_right 234 21 0 640722 20398083 = (640722, 20398083) := by decide +kernel
private theorem upper3101ProjectionD11Device48_right : pluckerUGFast 93 29 29 12 122 12 = (640722, 20398083) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device48_right root_upper3101ProjectionD11Device48_right cm_upper3101ProjectionD11Device48_right rl_upper3101ProjectionD11Device48_right
  rw [show 29 + 122 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device48_right_0]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device48_right_1]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device48_right_2]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device48_right_3]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device48_right_4]
  exact upper3101ProjectionD11Device48_right_5
private def cML_upper3101ProjectionD11Device48_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_upper3101ProjectionD11Device48_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225]
private theorem cMF_upper3101ProjectionD11Device48_left : cFastB 29 29 12 122 29 29 = 234 := by decide +kernel
private theorem root_upper3101ProjectionD11Device48_left : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device48_left : buildCMid 29 29 12 122 (nmin (93 + 1) 29) 0 = cML_upper3101ProjectionD11Device48_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device48_left : buildRInf 0 234 200 1 = rIL_upper3101ProjectionD11Device48_left := by decide +kernel
private theorem upper3101ProjectionD11Device48_left_0 : pluckerChunk 93 29 29 12 122 0 15 cML_upper3101ProjectionD11Device48_left rIL_upper3101ProjectionD11Device48_left 234 26 125 0 0 = (141554, 403150) := by decide +kernel
private theorem upper3101ProjectionD11Device48_left_1 : pluckerChunk 93 29 29 12 122 0 15 cML_upper3101ProjectionD11Device48_left rIL_upper3101ProjectionD11Device48_left 234 26 99 141554 403150 = (561544, 4356594) := by decide +kernel
private theorem upper3101ProjectionD11Device48_left_2 : pluckerChunk 93 29 29 12 122 0 15 cML_upper3101ProjectionD11Device48_left rIL_upper3101ProjectionD11Device48_left 234 26 73 561544 4356594 = (849968, 13237905) := by decide +kernel
private theorem upper3101ProjectionD11Device48_left_3 : pluckerChunk 93 29 29 12 122 0 15 cML_upper3101ProjectionD11Device48_left rIL_upper3101ProjectionD11Device48_left 234 26 47 849968 13237905 = (980674, 20458770) := by decide +kernel
private theorem upper3101ProjectionD11Device48_left_4 : pluckerChunk 93 29 29 12 122 0 15 cML_upper3101ProjectionD11Device48_left rIL_upper3101ProjectionD11Device48_left 234 26 21 980674 20458770 = (994588, 21510846) := by decide +kernel
private theorem upper3101ProjectionD11Device48_left_5 : pluckerChunk 93 29 29 12 122 0 15 cML_upper3101ProjectionD11Device48_left rIL_upper3101ProjectionD11Device48_left 234 21 0 994588 21510846 = (994588, 21510846) := by decide +kernel
private theorem upper3101ProjectionD11Device48_left : pluckerUGFast 93 29 29 12 122 0 = (994588, 21510846) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device48_left root_upper3101ProjectionD11Device48_left cm_upper3101ProjectionD11Device48_left rl_upper3101ProjectionD11Device48_left
  rw [show 29 + 122 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device48_left_0]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device48_left_1]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device48_left_2]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device48_left_3]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device48_left_4]
  exact upper3101ProjectionD11Device48_left_5
theorem upper3101ProjectionD11Device48_ok : proved 3101 3200 upper3101ProjectionD11Device48 := by
  change skewCheck 3101 3200 319 0 ⟨68,93,29,29,12,12,64⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device48_count upper3101ProjectionD11Device48_rank upper3101ProjectionD11Device48_left upper3101ProjectionD11Device48_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper3101ProjectionD11Device49 : Device := ⟨⟨43,59,17,17,6,4,69⟩, 319, 0⟩
private theorem upper3101ProjectionD11Device49_count : triStatsFast 59 17 17 6 = (4326, 145334, 45528) := by decide +kernel
private theorem upper3101ProjectionD11Device49_rank_0 : triRankChunk 43 17 17 6 60 0 0 = 55258 := by decide +kernel
private theorem upper3101ProjectionD11Device49_rank : triRankFastB 43 59 17 17 6 = 55258 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device49_rank_0
private def cML_upper3101ProjectionD11Device49_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_upper3101ProjectionD11Device49_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80]
private theorem cMF_upper3101ProjectionD11Device49_right : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_upper3101ProjectionD11Device49_right : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device49_right : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_upper3101ProjectionD11Device49_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device49_right : buildRInf 4 84 200 1 = rIL_upper3101ProjectionD11Device49_right := by decide +kernel
private theorem upper3101ProjectionD11Device49_right_0 : pluckerChunk 59 17 17 6 76 4 9 cML_upper3101ProjectionD11Device49_right rIL_upper3101ProjectionD11Device49_right 84 26 67 0 0 = (55835, 476705) := by decide +kernel
private theorem upper3101ProjectionD11Device49_right_1 : pluckerChunk 59 17 17 6 76 4 9 cML_upper3101ProjectionD11Device49_right rIL_upper3101ProjectionD11Device49_right 84 26 41 55835 476705 = (107549, 1799455) := by decide +kernel
private theorem upper3101ProjectionD11Device49_right_2 : pluckerChunk 59 17 17 6 76 4 9 cML_upper3101ProjectionD11Device49_right rIL_upper3101ProjectionD11Device49_right 84 26 15 107549 1799455 = (112724, 2034622) := by decide +kernel
private theorem upper3101ProjectionD11Device49_right_3 : pluckerChunk 59 17 17 6 76 4 9 cML_upper3101ProjectionD11Device49_right rIL_upper3101ProjectionD11Device49_right 84 15 0 112724 2034622 = (112724, 2034622) := by decide +kernel
private theorem upper3101ProjectionD11Device49_right : pluckerUGFast 59 17 17 6 76 4 = (112724, 2034622) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device49_right root_upper3101ProjectionD11Device49_right cm_upper3101ProjectionD11Device49_right rl_upper3101ProjectionD11Device49_right
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device49_right_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device49_right_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device49_right_2]
  exact upper3101ProjectionD11Device49_right_3
private def cML_upper3101ProjectionD11Device49_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_upper3101ProjectionD11Device49_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_upper3101ProjectionD11Device49_left : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_upper3101ProjectionD11Device49_left : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device49_left : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_upper3101ProjectionD11Device49_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device49_left : buildRInf 0 84 200 1 = rIL_upper3101ProjectionD11Device49_left := by decide +kernel
private theorem upper3101ProjectionD11Device49_left_0 : pluckerChunk 59 17 17 6 76 0 9 cML_upper3101ProjectionD11Device49_left rIL_upper3101ProjectionD11Device49_left 84 26 67 0 0 = (62104, 232448) := by decide +kernel
private theorem upper3101ProjectionD11Device49_left_1 : pluckerChunk 59 17 17 6 76 0 9 cML_upper3101ProjectionD11Device49_left rIL_upper3101ProjectionD11Device49_left 84 26 41 62104 232448 = (130234, 1492977) := by decide +kernel
private theorem upper3101ProjectionD11Device49_left_2 : pluckerChunk 59 17 17 6 76 0 9 cML_upper3101ProjectionD11Device49_left rIL_upper3101ProjectionD11Device49_left 84 26 15 130234 1492977 = (144994, 2080789) := by decide +kernel
private theorem upper3101ProjectionD11Device49_left_3 : pluckerChunk 59 17 17 6 76 0 9 cML_upper3101ProjectionD11Device49_left rIL_upper3101ProjectionD11Device49_left 84 15 0 144994 2080789 = (144994, 2080789) := by decide +kernel
private theorem upper3101ProjectionD11Device49_left : pluckerUGFast 59 17 17 6 76 0 = (144994, 2080789) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device49_left root_upper3101ProjectionD11Device49_left cm_upper3101ProjectionD11Device49_left rl_upper3101ProjectionD11Device49_left
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device49_left_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device49_left_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device49_left_2]
  exact upper3101ProjectionD11Device49_left_3
theorem upper3101ProjectionD11Device49_ok : proved 3101 3200 upper3101ProjectionD11Device49 := by
  change skewCheck 3101 3200 319 0 ⟨43,59,17,17,6,4,69⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device49_count upper3101ProjectionD11Device49_rank upper3101ProjectionD11Device49_left upper3101ProjectionD11Device49_right (by decide +kernel)

def upper3101ProjectionD11Device50 : Device := ⟨⟨32,44,12,12,4,1,97⟩, 319, 0⟩
private theorem upper3101ProjectionD11Device50_count : triStatsFast 44 12 12 4 = (1755, 43680, 12870) := by decide +kernel
private theorem upper3101ProjectionD11Device50_rank_0 : triRankChunk 32 12 12 4 45 0 0 = 16900 := by decide +kernel
private theorem upper3101ProjectionD11Device50_rank : triRankFastB 32 44 12 12 4 = 16900 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device50_rank_0
private def cML_upper3101ProjectionD11Device50_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_upper3101ProjectionD11Device50_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39]
private theorem cMF_upper3101ProjectionD11Device50_right : cFastB 12 12 4 56 12 12 = 45 := by decide +kernel
private theorem root_upper3101ProjectionD11Device50_right : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device50_right : buildCMid 12 12 4 56 (nmin (44 + 1) 12) 0 = cML_upper3101ProjectionD11Device50_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device50_right : buildRInf 1 45 200 1 = rIL_upper3101ProjectionD11Device50_right := by decide +kernel
private theorem upper3101ProjectionD11Device50_right_0 : pluckerChunk 44 12 12 4 56 1 6 cML_upper3101ProjectionD11Device50_right rIL_upper3101ProjectionD11Device50_right 45 26 42 0 0 = (26788, 178097) := by decide +kernel
private theorem upper3101ProjectionD11Device50_right_1 : pluckerChunk 44 12 12 4 56 1 6 cML_upper3101ProjectionD11Device50_right rIL_upper3101ProjectionD11Device50_right 45 26 16 26788 178097 = (39617, 478533) := by decide +kernel
private theorem upper3101ProjectionD11Device50_right_2 : pluckerChunk 44 12 12 4 56 1 6 cML_upper3101ProjectionD11Device50_right rIL_upper3101ProjectionD11Device50_right 45 16 0 39617 478533 = (39623, 478790) := by decide +kernel
private theorem upper3101ProjectionD11Device50_right : pluckerUGFast 44 12 12 4 56 1 = (39623, 478790) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device50_right root_upper3101ProjectionD11Device50_right cm_upper3101ProjectionD11Device50_right rl_upper3101ProjectionD11Device50_right
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device50_right_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device50_right_1]
  exact upper3101ProjectionD11Device50_right_2
private def cML_upper3101ProjectionD11Device50_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_upper3101ProjectionD11Device50_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_upper3101ProjectionD11Device50_left : cFastB 12 12 4 56 12 12 = 45 := by decide +kernel
private theorem root_upper3101ProjectionD11Device50_left : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device50_left : buildCMid 12 12 4 56 (nmin (44 + 1) 12) 0 = cML_upper3101ProjectionD11Device50_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device50_left : buildRInf 0 45 200 1 = rIL_upper3101ProjectionD11Device50_left := by decide +kernel
private theorem upper3101ProjectionD11Device50_left_0 : pluckerChunk 44 12 12 4 56 0 6 cML_upper3101ProjectionD11Device50_left rIL_upper3101ProjectionD11Device50_left 45 26 42 0 0 = (28153, 144652) := by decide +kernel
private theorem upper3101ProjectionD11Device50_left_1 : pluckerChunk 44 12 12 4 56 0 6 cML_upper3101ProjectionD11Device50_left rIL_upper3101ProjectionD11Device50_left 45 26 16 28153 144652 = (43480, 478158) := by decide +kernel
private theorem upper3101ProjectionD11Device50_left_2 : pluckerChunk 44 12 12 4 56 0 6 cML_upper3101ProjectionD11Device50_left rIL_upper3101ProjectionD11Device50_left 45 16 0 43480 478158 = (43569, 481753) := by decide +kernel
private theorem upper3101ProjectionD11Device50_left : pluckerUGFast 44 12 12 4 56 0 = (43569, 481753) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device50_left root_upper3101ProjectionD11Device50_left cm_upper3101ProjectionD11Device50_left rl_upper3101ProjectionD11Device50_left
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device50_left_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device50_left_1]
  exact upper3101ProjectionD11Device50_left_2
theorem upper3101ProjectionD11Device50_ok : proved 3101 3200 upper3101ProjectionD11Device50 := by
  change skewCheck 3101 3200 319 0 ⟨32,44,12,12,4,1,97⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device50_count upper3101ProjectionD11Device50_rank upper3101ProjectionD11Device50_left upper3101ProjectionD11Device50_right (by decide +kernel)

def upper3101ProjectionD11Device51 : Device := ⟨⟨32,44,11,11,3,0,117⟩, 319, 0⟩
private theorem upper3101ProjectionD11Device51_count : triStatsFast 44 11 11 3 = (1422, 35052, 9274) := by decide +kernel
private theorem upper3101ProjectionD11Device51_rank_0 : triRankChunk 32 11 11 3 45 0 0 = 13900 := by decide +kernel
private theorem upper3101ProjectionD11Device51_rank : triRankFastB 32 44 11 11 3 = 13900 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device51_rank_0
private def cML_upper3101ProjectionD11Device51_right : List ℕ := [1, 3, 6, 10, 14, 18, 22, 26, 30, 33, 35]
private def rIL_upper3101ProjectionD11Device51_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem cMF_upper3101ProjectionD11Device51_right : cFastB 11 11 3 55 11 11 = 36 := by decide +kernel
private theorem root_upper3101ProjectionD11Device51_right : Nat.sqrt 36 = 6 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device51_right : buildCMid 11 11 3 55 (nmin (44 + 1) 11) 0 = cML_upper3101ProjectionD11Device51_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device51_right : buildRInf 0 36 200 1 = rIL_upper3101ProjectionD11Device51_right := by decide +kernel
private theorem upper3101ProjectionD11Device51_right_0 : pluckerChunk 44 11 11 3 55 0 6 cML_upper3101ProjectionD11Device51_right rIL_upper3101ProjectionD11Device51_right 36 26 40 0 0 = (23385, 133041) := by decide +kernel
private theorem upper3101ProjectionD11Device51_right_1 : pluckerChunk 44 11 11 3 55 0 6 cML_upper3101ProjectionD11Device51_right rIL_upper3101ProjectionD11Device51_right 36 26 14 23385 133041 = (34773, 394787) := by decide +kernel
private theorem upper3101ProjectionD11Device51_right_2 : pluckerChunk 44 11 11 3 55 0 6 cML_upper3101ProjectionD11Device51_right rIL_upper3101ProjectionD11Device51_right 36 14 0 34773 394787 = (34796, 395750) := by decide +kernel
private theorem upper3101ProjectionD11Device51_right : pluckerUGFast 44 11 11 3 55 0 = (34796, 395750) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device51_right root_upper3101ProjectionD11Device51_right cm_upper3101ProjectionD11Device51_right rl_upper3101ProjectionD11Device51_right
  rw [show 11 + 55 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device51_right_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device51_right_1]
  exact upper3101ProjectionD11Device51_right_2
private def cML_upper3101ProjectionD11Device51_left : List ℕ := [1, 3, 6, 10, 14, 18, 22, 26, 30, 33, 35]
private def rIL_upper3101ProjectionD11Device51_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem cMF_upper3101ProjectionD11Device51_left : cFastB 11 11 3 55 11 11 = 36 := by decide +kernel
private theorem root_upper3101ProjectionD11Device51_left : Nat.sqrt 36 = 6 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device51_left : buildCMid 11 11 3 55 (nmin (44 + 1) 11) 0 = cML_upper3101ProjectionD11Device51_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device51_left : buildRInf 0 36 200 1 = rIL_upper3101ProjectionD11Device51_left := by decide +kernel
private theorem upper3101ProjectionD11Device51_left_0 : pluckerChunk 44 11 11 3 55 0 6 cML_upper3101ProjectionD11Device51_left rIL_upper3101ProjectionD11Device51_left 36 26 40 0 0 = (23385, 133041) := by decide +kernel
private theorem upper3101ProjectionD11Device51_left_1 : pluckerChunk 44 11 11 3 55 0 6 cML_upper3101ProjectionD11Device51_left rIL_upper3101ProjectionD11Device51_left 36 26 14 23385 133041 = (34773, 394787) := by decide +kernel
private theorem upper3101ProjectionD11Device51_left_2 : pluckerChunk 44 11 11 3 55 0 6 cML_upper3101ProjectionD11Device51_left rIL_upper3101ProjectionD11Device51_left 36 14 0 34773 394787 = (34796, 395750) := by decide +kernel
private theorem upper3101ProjectionD11Device51_left : pluckerUGFast 44 11 11 3 55 0 = (34796, 395750) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device51_left root_upper3101ProjectionD11Device51_left cm_upper3101ProjectionD11Device51_left rl_upper3101ProjectionD11Device51_left
  rw [show 11 + 55 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device51_left_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device51_left_1]
  exact upper3101ProjectionD11Device51_left_2
theorem upper3101ProjectionD11Device51_ok : proved 3101 3200 upper3101ProjectionD11Device51 := by
  change skewCheck 3101 3200 319 0 ⟨32,44,11,11,3,0,117⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device51_count upper3101ProjectionD11Device51_rank upper3101ProjectionD11Device51_left upper3101ProjectionD11Device51_right (by decide +kernel)

def upper3101ProjectionD11Device52 : Device := ⟨⟨29,40,10,10,3,0,231⟩, 229, 0⟩
private theorem upper3101ProjectionD11Device52_count : triStatsFast 40 10 10 3 = (1152, 25816, 6920) := by decide +kernel
private theorem upper3101ProjectionD11Device52_rank_0 : triRankChunk 29 10 10 3 41 0 0 = 10180 := by decide +kernel
private theorem upper3101ProjectionD11Device52_rank : triRankFastB 29 40 10 10 3 = 10180 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device52_rank_0
private def cML_upper3101ProjectionD11Device52_right : List ℕ := [1, 3, 6, 10, 14, 18, 22, 26, 29, 31]
private def rIL_upper3101ProjectionD11Device52_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem cMF_upper3101ProjectionD11Device52_right : cFastB 10 10 3 50 10 10 = 32 := by decide +kernel
private theorem root_upper3101ProjectionD11Device52_right : Nat.sqrt 32 = 5 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device52_right : buildCMid 10 10 3 50 (nmin (40 + 1) 10) 0 = cML_upper3101ProjectionD11Device52_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device52_right : buildRInf 0 32 200 1 = rIL_upper3101ProjectionD11Device52_right := by decide +kernel
private theorem upper3101ProjectionD11Device52_right_0 : pluckerChunk 40 10 10 3 50 0 5 cML_upper3101ProjectionD11Device52_right rIL_upper3101ProjectionD11Device52_right 32 26 34 0 0 = (18819, 111806) := by decide +kernel
private theorem upper3101ProjectionD11Device52_right_1 : pluckerChunk 40 10 10 3 50 0 5 cML_upper3101ProjectionD11Device52_right rIL_upper3101ProjectionD11Device52_right 32 26 8 18819 111806 = (25714, 266691) := by decide +kernel
private theorem upper3101ProjectionD11Device52_right_2 : pluckerChunk 40 10 10 3 50 0 5 cML_upper3101ProjectionD11Device52_right rIL_upper3101ProjectionD11Device52_right 32 8 0 25714 266691 = (25714, 266691) := by decide +kernel
private theorem upper3101ProjectionD11Device52_right : pluckerUGFast 40 10 10 3 50 0 = (25714, 266691) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device52_right root_upper3101ProjectionD11Device52_right cm_upper3101ProjectionD11Device52_right rl_upper3101ProjectionD11Device52_right
  rw [show 10 + 50 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device52_right_0]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device52_right_1]
  exact upper3101ProjectionD11Device52_right_2
private def cML_upper3101ProjectionD11Device52_left : List ℕ := [1, 3, 6, 10, 14, 18, 22, 26, 29, 31]
private def rIL_upper3101ProjectionD11Device52_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem cMF_upper3101ProjectionD11Device52_left : cFastB 10 10 3 50 10 10 = 32 := by decide +kernel
private theorem root_upper3101ProjectionD11Device52_left : Nat.sqrt 32 = 5 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device52_left : buildCMid 10 10 3 50 (nmin (40 + 1) 10) 0 = cML_upper3101ProjectionD11Device52_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device52_left : buildRInf 0 32 200 1 = rIL_upper3101ProjectionD11Device52_left := by decide +kernel
private theorem upper3101ProjectionD11Device52_left_0 : pluckerChunk 40 10 10 3 50 0 5 cML_upper3101ProjectionD11Device52_left rIL_upper3101ProjectionD11Device52_left 32 26 34 0 0 = (18819, 111806) := by decide +kernel
private theorem upper3101ProjectionD11Device52_left_1 : pluckerChunk 40 10 10 3 50 0 5 cML_upper3101ProjectionD11Device52_left rIL_upper3101ProjectionD11Device52_left 32 26 8 18819 111806 = (25714, 266691) := by decide +kernel
private theorem upper3101ProjectionD11Device52_left_2 : pluckerChunk 40 10 10 3 50 0 5 cML_upper3101ProjectionD11Device52_left rIL_upper3101ProjectionD11Device52_left 32 8 0 25714 266691 = (25714, 266691) := by decide +kernel
private theorem upper3101ProjectionD11Device52_left : pluckerUGFast 40 10 10 3 50 0 = (25714, 266691) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device52_left root_upper3101ProjectionD11Device52_left cm_upper3101ProjectionD11Device52_left rl_upper3101ProjectionD11Device52_left
  rw [show 10 + 50 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device52_left_0]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device52_left_1]
  exact upper3101ProjectionD11Device52_left_2
theorem upper3101ProjectionD11Device52_ok : proved 3101 3200 upper3101ProjectionD11Device52 := by
  change skewCheck 3101 3200 229 0 ⟨29,40,10,10,3,0,231⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device52_count upper3101ProjectionD11Device52_rank upper3101ProjectionD11Device52_left upper3101ProjectionD11Device52_right (by decide +kernel)

def upper3101ProjectionD11Device53 : Device := ⟨⟨54,74,21,21,8,14,151⟩, 319, 0⟩
private theorem upper3101ProjectionD11Device53_count : triStatsFast 74 21 21 8 = (8127, 341922, 107214) := by decide +kernel
private theorem upper3101ProjectionD11Device53_rank_0 : triRankChunk 54 21 21 8 70 5 0 = 128526 := by decide +kernel
private theorem upper3101ProjectionD11Device53_rank_1 : triRankChunk 54 21 21 8 5 0 128526 = 130311 := by decide +kernel
private theorem upper3101ProjectionD11Device53_rank : triRankFastB 54 74 21 21 8 = 130311 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD11Device53_rank_0]
  exact upper3101ProjectionD11Device53_rank_1
private def cML_upper3101ProjectionD11Device53_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_upper3101ProjectionD11Device53_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem cMF_upper3101ProjectionD11Device53_right : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_upper3101ProjectionD11Device53_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device53_right : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_upper3101ProjectionD11Device53_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device53_right : buildRInf 14 126 200 1 = rIL_upper3101ProjectionD11Device53_right := by decide +kernel
private theorem upper3101ProjectionD11Device53_right_0 : pluckerChunk 74 21 21 8 95 14 11 cML_upper3101ProjectionD11Device53_right rIL_upper3101ProjectionD11Device53_right 126 26 90 0 0 = (76453, 1344513) := by decide +kernel
private theorem upper3101ProjectionD11Device53_right_1 : pluckerChunk 74 21 21 8 95 14 11 cML_upper3101ProjectionD11Device53_right rIL_upper3101ProjectionD11Device53_right 126 26 64 76453 1344513 = (173485, 4566576) := by decide +kernel
private theorem upper3101ProjectionD11Device53_right_2 : pluckerChunk 74 21 21 8 95 14 11 cML_upper3101ProjectionD11Device53_right rIL_upper3101ProjectionD11Device53_right 126 26 38 173485 4566576 = (191461, 5546578) := by decide +kernel
private theorem upper3101ProjectionD11Device53_right_3 : pluckerChunk 74 21 21 8 95 14 11 cML_upper3101ProjectionD11Device53_right rIL_upper3101ProjectionD11Device53_right 126 26 12 191461 5546578 = (191461, 5546578) := by decide +kernel
private theorem upper3101ProjectionD11Device53_right_4 : pluckerChunk 74 21 21 8 95 14 11 cML_upper3101ProjectionD11Device53_right rIL_upper3101ProjectionD11Device53_right 126 12 0 191461 5546578 = (191461, 5546578) := by decide +kernel
private theorem upper3101ProjectionD11Device53_right : pluckerUGFast 74 21 21 8 95 14 = (191461, 5546578) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device53_right root_upper3101ProjectionD11Device53_right cm_upper3101ProjectionD11Device53_right rl_upper3101ProjectionD11Device53_right
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device53_right_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device53_right_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device53_right_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device53_right_3]
  exact upper3101ProjectionD11Device53_right_4
private def cML_upper3101ProjectionD11Device53_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_upper3101ProjectionD11Device53_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_upper3101ProjectionD11Device53_left : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_upper3101ProjectionD11Device53_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device53_left : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_upper3101ProjectionD11Device53_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device53_left : buildRInf 0 126 200 1 = rIL_upper3101ProjectionD11Device53_left := by decide +kernel
private theorem upper3101ProjectionD11Device53_left_0 : pluckerChunk 74 21 21 8 95 0 11 cML_upper3101ProjectionD11Device53_left rIL_upper3101ProjectionD11Device53_left 126 26 90 0 0 = (99223, 309542) := by decide +kernel
private theorem upper3101ProjectionD11Device53_left_1 : pluckerChunk 74 21 21 8 95 0 11 cML_upper3101ProjectionD11Device53_left rIL_upper3101ProjectionD11Device53_left 126 26 64 99223 309542 = (258133, 2692183) := by decide +kernel
private theorem upper3101ProjectionD11Device53_left_2 : pluckerChunk 74 21 21 8 95 0 11 cML_upper3101ProjectionD11Device53_left rIL_upper3101ProjectionD11Device53_left 126 26 38 258133 2692183 = (333466, 5626685) := by decide +kernel
private theorem upper3101ProjectionD11Device53_left_3 : pluckerChunk 74 21 21 8 95 0 11 cML_upper3101ProjectionD11Device53_left rIL_upper3101ProjectionD11Device53_left 126 26 12 333466 5626685 = (341491, 6099219) := by decide +kernel
private theorem upper3101ProjectionD11Device53_left_4 : pluckerChunk 74 21 21 8 95 0 11 cML_upper3101ProjectionD11Device53_left rIL_upper3101ProjectionD11Device53_left 126 12 0 341491 6099219 = (341491, 6099219) := by decide +kernel
private theorem upper3101ProjectionD11Device53_left : pluckerUGFast 74 21 21 8 95 0 = (341491, 6099219) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device53_left root_upper3101ProjectionD11Device53_left cm_upper3101ProjectionD11Device53_left rl_upper3101ProjectionD11Device53_left
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device53_left_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device53_left_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device53_left_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device53_left_3]
  exact upper3101ProjectionD11Device53_left_4
theorem upper3101ProjectionD11Device53_ok : proved 3101 3200 upper3101ProjectionD11Device53 := by
  change skewCheck 3101 3200 319 0 ⟨54,74,21,21,8,14,151⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device53_count upper3101ProjectionD11Device53_rank upper3101ProjectionD11Device53_left upper3101ProjectionD11Device53_right (by decide +kernel)

def upper3101ProjectionD11Device54 : Device := ⟨⟨40,55,15,15,5,6,275⟩, 319, 0⟩
private theorem upper3101ProjectionD11Device54_count : triStatsFast 55 15 15 5 = (3201, 99605, 29460) := by decide +kernel
private theorem upper3101ProjectionD11Device54_rank_0 : triRankChunk 40 15 15 5 56 0 0 = 38340 := by decide +kernel
private theorem upper3101ProjectionD11Device54_rank : triRankFastB 40 55 15 15 5 = 38340 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device54_rank_0
private def cML_upper3101ProjectionD11Device54_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_upper3101ProjectionD11Device54_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58]
private theorem cMF_upper3101ProjectionD11Device54_right : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem root_upper3101ProjectionD11Device54_right : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device54_right : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_upper3101ProjectionD11Device54_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device54_right : buildRInf 6 66 200 1 = rIL_upper3101ProjectionD11Device54_right := by decide +kernel
private theorem upper3101ProjectionD11Device54_right_0 : pluckerChunk 55 15 15 5 70 6 8 cML_upper3101ProjectionD11Device54_right rIL_upper3101ProjectionD11Device54_right 66 26 59 0 0 = (40908, 466676) := by decide +kernel
private theorem upper3101ProjectionD11Device54_right_1 : pluckerChunk 55 15 15 5 70 6 8 cML_upper3101ProjectionD11Device54_right rIL_upper3101ProjectionD11Device54_right 66 26 33 40908 466676 = (68889, 1277391) := by decide +kernel
private theorem upper3101ProjectionD11Device54_right_2 : pluckerChunk 55 15 15 5 70 6 8 cML_upper3101ProjectionD11Device54_right rIL_upper3101ProjectionD11Device54_right 66 26 7 68889 1277391 = (69413, 1302718) := by decide +kernel
private theorem upper3101ProjectionD11Device54_right_3 : pluckerChunk 55 15 15 5 70 6 8 cML_upper3101ProjectionD11Device54_right rIL_upper3101ProjectionD11Device54_right 66 7 0 69413 1302718 = (69413, 1302718) := by decide +kernel
private theorem upper3101ProjectionD11Device54_right : pluckerUGFast 55 15 15 5 70 6 = (69413, 1302718) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device54_right root_upper3101ProjectionD11Device54_right cm_upper3101ProjectionD11Device54_right rl_upper3101ProjectionD11Device54_right
  rw [show 15 + 70 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device54_right_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device54_right_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device54_right_2]
  exact upper3101ProjectionD11Device54_right_3
private def cML_upper3101ProjectionD11Device54_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_upper3101ProjectionD11Device54_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_upper3101ProjectionD11Device54_left : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem root_upper3101ProjectionD11Device54_left : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device54_left : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_upper3101ProjectionD11Device54_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device54_left : buildRInf 0 66 200 1 = rIL_upper3101ProjectionD11Device54_left := by decide +kernel
private theorem upper3101ProjectionD11Device54_left_0 : pluckerChunk 55 15 15 5 70 0 8 cML_upper3101ProjectionD11Device54_left rIL_upper3101ProjectionD11Device54_left 66 26 59 0 0 = (48980, 207941) := by decide +kernel
private theorem upper3101ProjectionD11Device54_left_1 : pluckerChunk 55 15 15 5 70 0 8 cML_upper3101ProjectionD11Device54_left rIL_upper3101ProjectionD11Device54_left 66 26 33 48980 207941 = (93352, 1114836) := by decide +kernel
private theorem upper3101ProjectionD11Device54_left_2 : pluckerChunk 55 15 15 5 70 0 8 cML_upper3101ProjectionD11Device54_left rIL_upper3101ProjectionD11Device54_left 66 26 7 93352 1114836 = (99286, 1355110) := by decide +kernel
private theorem upper3101ProjectionD11Device54_left_3 : pluckerChunk 55 15 15 5 70 0 8 cML_upper3101ProjectionD11Device54_left rIL_upper3101ProjectionD11Device54_left 66 7 0 99286 1355110 = (99286, 1355110) := by decide +kernel
private theorem upper3101ProjectionD11Device54_left : pluckerUGFast 55 15 15 5 70 0 = (99286, 1355110) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device54_left root_upper3101ProjectionD11Device54_left cm_upper3101ProjectionD11Device54_left rl_upper3101ProjectionD11Device54_left
  rw [show 15 + 70 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device54_left_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device54_left_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device54_left_2]
  exact upper3101ProjectionD11Device54_left_3
theorem upper3101ProjectionD11Device54_ok : proved 3101 3200 upper3101ProjectionD11Device54 := by
  change skewCheck 3101 3200 319 0 ⟨40,55,15,15,5,6,275⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device54_count upper3101ProjectionD11Device54_rank upper3101ProjectionD11Device54_left upper3101ProjectionD11Device54_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper3101ProjectionD11Device55 : Device := ⟨⟨35,48,13,13,5,4,301⟩, 319, 0⟩
private theorem upper3101ProjectionD11Device55_count : triStatsFast 48 13 13 5 = (2295, 62280, 18650) := by decide +kernel
private theorem upper3101ProjectionD11Device55_rank_0 : triRankChunk 35 13 13 5 49 0 0 = 24204 := by decide +kernel
private theorem upper3101ProjectionD11Device55_rank : triRankFastB 35 48 13 13 5 = 24204 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD11Device55_rank_0
private def cML_upper3101ProjectionD11Device55_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_upper3101ProjectionD11Device55_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51]
private theorem cMF_upper3101ProjectionD11Device55_right : cFastB 13 13 5 61 13 13 = 54 := by decide +kernel
private theorem root_upper3101ProjectionD11Device55_right : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device55_right : buildCMid 13 13 5 61 (nmin (48 + 1) 13) 0 = cML_upper3101ProjectionD11Device55_right := by decide +kernel
private theorem rl_upper3101ProjectionD11Device55_right : buildRInf 4 54 200 1 = rIL_upper3101ProjectionD11Device55_right := by decide +kernel
private theorem upper3101ProjectionD11Device55_right_0 : pluckerChunk 48 13 13 5 61 4 7 cML_upper3101ProjectionD11Device55_right rIL_upper3101ProjectionD11Device55_right 54 26 48 0 0 = (31049, 307023) := by decide +kernel
private theorem upper3101ProjectionD11Device55_right_1 : pluckerChunk 48 13 13 5 61 4 7 cML_upper3101ProjectionD11Device55_right rIL_upper3101ProjectionD11Device55_right 54 26 22 31049 307023 = (46588, 724830) := by decide +kernel
private theorem upper3101ProjectionD11Device55_right_2 : pluckerChunk 48 13 13 5 61 4 7 cML_upper3101ProjectionD11Device55_right rIL_upper3101ProjectionD11Device55_right 54 22 0 46588 724830 = (46591, 724972) := by decide +kernel
private theorem upper3101ProjectionD11Device55_right : pluckerUGFast 48 13 13 5 61 4 = (46591, 724972) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device55_right root_upper3101ProjectionD11Device55_right cm_upper3101ProjectionD11Device55_right rl_upper3101ProjectionD11Device55_right
  rw [show 13 + 61 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device55_right_0]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device55_right_1]
  exact upper3101ProjectionD11Device55_right_2
private def cML_upper3101ProjectionD11Device55_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_upper3101ProjectionD11Device55_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_upper3101ProjectionD11Device55_left : cFastB 13 13 5 61 13 13 = 54 := by decide +kernel
private theorem root_upper3101ProjectionD11Device55_left : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_upper3101ProjectionD11Device55_left : buildCMid 13 13 5 61 (nmin (48 + 1) 13) 0 = cML_upper3101ProjectionD11Device55_left := by decide +kernel
private theorem rl_upper3101ProjectionD11Device55_left : buildRInf 0 54 200 1 = rIL_upper3101ProjectionD11Device55_left := by decide +kernel
private theorem upper3101ProjectionD11Device55_left_0 : pluckerChunk 48 13 13 5 61 0 7 cML_upper3101ProjectionD11Device55_left rIL_upper3101ProjectionD11Device55_left 54 26 48 0 0 = (36255, 170951) := by decide +kernel
private theorem upper3101ProjectionD11Device55_left_1 : pluckerChunk 48 13 13 5 61 0 7 cML_upper3101ProjectionD11Device55_left rIL_upper3101ProjectionD11Device55_left 54 26 22 36255 170951 = (61304, 708255) := by decide +kernel
private theorem upper3101ProjectionD11Device55_left_2 : pluckerChunk 48 13 13 5 61 0 7 cML_upper3101ProjectionD11Device55_left rIL_upper3101ProjectionD11Device55_left 54 22 0 61304 708255 = (62239, 745707) := by decide +kernel
private theorem upper3101ProjectionD11Device55_left : pluckerUGFast 48 13 13 5 61 0 = (62239, 745707) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD11Device55_left root_upper3101ProjectionD11Device55_left cm_upper3101ProjectionD11Device55_left rl_upper3101ProjectionD11Device55_left
  rw [show 13 + 61 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device55_left_0]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD11Device55_left_1]
  exact upper3101ProjectionD11Device55_left_2
theorem upper3101ProjectionD11Device55_ok : proved 3101 3200 upper3101ProjectionD11Device55 := by
  change skewCheck 3101 3200 319 0 ⟨35,48,13,13,5,4,301⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD11Device55_count upper3101ProjectionD11Device55_rank upper3101ProjectionD11Device55_left upper3101ProjectionD11Device55_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece9
