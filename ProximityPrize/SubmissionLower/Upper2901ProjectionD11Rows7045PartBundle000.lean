import ProximityPrize.SubmissionLower.Device7039

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper2901ProjectionD11Device1 : Device := ⟨⟨115,158,44,44,15,29,377⟩, 25000000, 15⟩
private theorem upper2901ProjectionD11Device1_count : triStatsFast 158 44 44 15 = (65760, 5895320, 1800600) := by decide +kernel
private theorem upper2901ProjectionD11Device1_rank_0 : triRankChunk 115 44 44 15 70 89 0 = 273787 := by decide +kernel
private theorem upper2901ProjectionD11Device1_rank_1 : triRankChunk 115 44 44 15 70 19 273787 = 2094420 := by decide +kernel
private theorem upper2901ProjectionD11Device1_rank_2 : triRankChunk 115 44 44 15 19 0 2094420 = 2228440 := by decide +kernel
private theorem upper2901ProjectionD11Device1_rank : triRankFastB 115 158 44 44 15 = 2228440 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 70 + 89 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device1_rank_0]
  rw [show 89 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device1_rank_1]
  exact upper2901ProjectionD11Device1_rank_2
private def cML_upper2901ProjectionD11Device1_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 344, 360, 375, 389, 402, 414, 425, 435, 444, 452, 459, 465, 470, 474, 477, 479]
private def rIL_upper2901ProjectionD11Device1_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469]
private theorem cMF_upper2901ProjectionD11Device1_right : cFastB 44 44 15 202 44 44 = 480 := by decide +kernel
private theorem root_upper2901ProjectionD11Device1_right : Nat.sqrt 480 = 21 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device1_right : buildCMid 44 44 15 202 (nmin (158 + 1) 44) 0 = cML_upper2901ProjectionD11Device1_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device1_right : buildRInf 29 480 200 1 = rIL_upper2901ProjectionD11Device1_right := by decide +kernel
private theorem upper2901ProjectionD11Device1_right_0 : pluckerChunk 158 44 44 15 202 29 21 cML_upper2901ProjectionD11Device1_right rIL_upper2901ProjectionD11Device1_right 480 26 220 0 0 = (203798, 6488432) := by decide +kernel
private theorem upper2901ProjectionD11Device1_right_1 : pluckerChunk 158 44 44 15 202 29 21 cML_upper2901ProjectionD11Device1_right rIL_upper2901ProjectionD11Device1_right 480 26 194 203798 6488432 = (1212462, 42917367) := by decide +kernel
private theorem upper2901ProjectionD11Device1_right_2 : pluckerChunk 158 44 44 15 202 29 21 cML_upper2901ProjectionD11Device1_right rIL_upper2901ProjectionD11Device1_right 480 26 168 1212462 42917367 = (2221600, 99243689) := by decide +kernel
private theorem upper2901ProjectionD11Device1_right_3 : pluckerChunk 158 44 44 15 202 29 21 cML_upper2901ProjectionD11Device1_right rIL_upper2901ProjectionD11Device1_right 480 26 142 2221600 99243689 = (2906258, 155154947) := by decide +kernel
private theorem upper2901ProjectionD11Device1_right_4 : pluckerChunk 158 44 44 15 202 29 21 cML_upper2901ProjectionD11Device1_right rIL_upper2901ProjectionD11Device1_right 480 26 116 2906258 155154947 = (3266436, 193778055) := by decide +kernel
private theorem upper2901ProjectionD11Device1_right_5 : pluckerChunk 158 44 44 15 202 29 21 cML_upper2901ProjectionD11Device1_right rIL_upper2901ProjectionD11Device1_right 480 26 90 3266436 193778055 = (3335322, 202779265) := by decide +kernel
private theorem upper2901ProjectionD11Device1_right_6 : pluckerChunk 158 44 44 15 202 29 21 cML_upper2901ProjectionD11Device1_right rIL_upper2901ProjectionD11Device1_right 480 26 64 3335322 202779265 = (3335322, 202779265) := by decide +kernel
private theorem upper2901ProjectionD11Device1_right_7 : pluckerChunk 158 44 44 15 202 29 21 cML_upper2901ProjectionD11Device1_right rIL_upper2901ProjectionD11Device1_right 480 26 38 3335322 202779265 = (3335322, 202779265) := by decide +kernel
private theorem upper2901ProjectionD11Device1_right_8 : pluckerChunk 158 44 44 15 202 29 21 cML_upper2901ProjectionD11Device1_right rIL_upper2901ProjectionD11Device1_right 480 26 12 3335322 202779265 = (3335322, 202779265) := by decide +kernel
private theorem upper2901ProjectionD11Device1_right_9 : pluckerChunk 158 44 44 15 202 29 21 cML_upper2901ProjectionD11Device1_right rIL_upper2901ProjectionD11Device1_right 480 12 0 3335322 202779265 = (3335322, 202779265) := by decide +kernel
private theorem upper2901ProjectionD11Device1_right : pluckerUGFast 158 44 44 15 202 29 = (3335322, 202779265) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device1_right root_upper2901ProjectionD11Device1_right cm_upper2901ProjectionD11Device1_right rl_upper2901ProjectionD11Device1_right
  rw [show 44 + 202 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device1_right_0]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device1_right_1]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device1_right_2]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device1_right_3]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device1_right_4]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device1_right_5]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device1_right_6]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device1_right_7]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device1_right_8]
  exact upper2901ProjectionD11Device1_right_9
private def cML_upper2901ProjectionD11Device1_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 344, 360, 375, 389, 402, 414, 425, 435, 444, 452, 459, 465, 470, 474, 477, 479]
private def rIL_upper2901ProjectionD11Device1_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452]
private theorem cMF_upper2901ProjectionD11Device1_left : cFastB 44 44 15 202 44 44 = 480 := by decide +kernel
private theorem root_upper2901ProjectionD11Device1_left : Nat.sqrt 480 = 21 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device1_left : buildCMid 44 44 15 202 (nmin (158 + 1) 44) 0 = cML_upper2901ProjectionD11Device1_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device1_left : buildRInf 15 480 200 1 = rIL_upper2901ProjectionD11Device1_left := by decide +kernel
private theorem upper2901ProjectionD11Device1_left_0 : pluckerChunk 158 44 44 15 202 15 21 cML_upper2901ProjectionD11Device1_left rIL_upper2901ProjectionD11Device1_left 480 26 220 0 0 = (228004, 4066460) := by decide +kernel
private theorem upper2901ProjectionD11Device1_left_1 : pluckerChunk 158 44 44 15 202 15 21 cML_upper2901ProjectionD11Device1_left rIL_upper2901ProjectionD11Device1_left 480 26 194 228004 4066460 = (1374085, 29301374) := by decide +kernel
private theorem upper2901ProjectionD11Device1_left_2 : pluckerChunk 158 44 44 15 202 15 21 cML_upper2901ProjectionD11Device1_left rIL_upper2901ProjectionD11Device1_left 480 26 168 1374085 29301374 = (2562956, 78564578) := by decide +kernel
private theorem upper2901ProjectionD11Device1_left_3 : pluckerChunk 158 44 44 15 202 15 21 cML_upper2901ProjectionD11Device1_left rIL_upper2901ProjectionD11Device1_left 480 26 142 2562956 78564578 = (3427352, 136758662) := by decide +kernel
private theorem upper2901ProjectionD11Device1_left_4 : pluckerChunk 158 44 44 15 202 15 21 cML_upper2901ProjectionD11Device1_left rIL_upper2901ProjectionD11Device1_left 480 26 116 3427352 136758662 = (3967268, 187011098) := by decide +kernel
private theorem upper2901ProjectionD11Device1_left_5 : pluckerChunk 158 44 44 15 202 15 21 cML_upper2901ProjectionD11Device1_left rIL_upper2901ProjectionD11Device1_left 480 26 90 3967268 187011098 = (4184489, 212665182) := by decide +kernel
private theorem upper2901ProjectionD11Device1_left_6 : pluckerChunk 158 44 44 15 202 15 21 cML_upper2901ProjectionD11Device1_left rIL_upper2901ProjectionD11Device1_left 480 26 64 4184489 212665182 = (4196808, 214402512) := by decide +kernel
private theorem upper2901ProjectionD11Device1_left_7 : pluckerChunk 158 44 44 15 202 15 21 cML_upper2901ProjectionD11Device1_left rIL_upper2901ProjectionD11Device1_left 480 26 38 4196808 214402512 = (4196808, 214402512) := by decide +kernel
private theorem upper2901ProjectionD11Device1_left_8 : pluckerChunk 158 44 44 15 202 15 21 cML_upper2901ProjectionD11Device1_left rIL_upper2901ProjectionD11Device1_left 480 26 12 4196808 214402512 = (4196808, 214402512) := by decide +kernel
private theorem upper2901ProjectionD11Device1_left_9 : pluckerChunk 158 44 44 15 202 15 21 cML_upper2901ProjectionD11Device1_left rIL_upper2901ProjectionD11Device1_left 480 12 0 4196808 214402512 = (4196808, 214402512) := by decide +kernel
private theorem upper2901ProjectionD11Device1_left : pluckerUGFast 158 44 44 15 202 15 = (4196808, 214402512) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device1_left root_upper2901ProjectionD11Device1_left cm_upper2901ProjectionD11Device1_left rl_upper2901ProjectionD11Device1_left
  rw [show 44 + 202 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device1_left_0]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device1_left_1]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device1_left_2]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device1_left_3]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device1_left_4]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device1_left_5]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device1_left_6]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device1_left_7]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device1_left_8]
  exact upper2901ProjectionD11Device1_left_9
theorem upper2901ProjectionD11Device1_ok : proved 2901 3100 upper2901ProjectionD11Device1 := by
  change skewCheck 2901 3100 25000000 15 ⟨115,158,44,44,15,29,377⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device1_count upper2901ProjectionD11Device1_rank upper2901ProjectionD11Device1_left upper2901ProjectionD11Device1_right (by decide +kernel)

def upper2901ProjectionD11Device2 : Device := ⟨⟨107,147,41,41,17,24,321⟩, 25000000, 17⟩
private theorem upper2901ProjectionD11Device2_count : triStatsFast 147 41 41 17 = (57375, 4787400, 1504815) := by decide +kernel
private theorem upper2901ProjectionD11Device2_rank_0 : triRankChunk 107 41 41 17 70 78 0 = 281834 := by decide +kernel
private theorem upper2901ProjectionD11Device2_rank_1 : triRankChunk 107 41 41 17 70 8 281834 = 1795044 := by decide +kernel
private theorem upper2901ProjectionD11Device2_rank_2 : triRankChunk 107 41 41 17 8 0 1795044 = 1807254 := by decide +kernel
private theorem upper2901ProjectionD11Device2_rank : triRankFastB 107 147 41 41 17 = 1807254 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 70 + 78 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device2_rank_0]
  rw [show 78 = 70 + 8 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device2_rank_1]
  exact upper2901ProjectionD11Device2_rank_2
private def cML_upper2901ProjectionD11Device2_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_upper2901ProjectionD11Device2_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432]
private theorem cMF_upper2901ProjectionD11Device2_right : cFastB 41 41 17 188 41 41 = 450 := by decide +kernel
private theorem root_upper2901ProjectionD11Device2_right : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device2_right : buildCMid 41 41 17 188 (nmin (147 + 1) 41) 0 = cML_upper2901ProjectionD11Device2_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device2_right : buildRInf 24 450 200 1 = rIL_upper2901ProjectionD11Device2_right := by decide +kernel
private theorem upper2901ProjectionD11Device2_right_0 : pluckerChunk 147 41 41 17 188 24 21 cML_upper2901ProjectionD11Device2_right rIL_upper2901ProjectionD11Device2_right 450 26 203 0 0 = (193424, 5191276) := by decide +kernel
private theorem upper2901ProjectionD11Device2_right_1 : pluckerChunk 147 41 41 17 188 24 21 cML_upper2901ProjectionD11Device2_right rIL_upper2901ProjectionD11Device2_right 450 26 177 193424 5191276 = (1128244, 34813750) := by decide +kernel
private theorem upper2901ProjectionD11Device2_right_2 : pluckerChunk 147 41 41 17 188 24 21 cML_upper2901ProjectionD11Device2_right rIL_upper2901ProjectionD11Device2_right 450 26 151 1128244 34813750 = (1997866, 80660551) := by decide +kernel
private theorem upper2901ProjectionD11Device2_right_3 : pluckerChunk 147 41 41 17 188 24 21 cML_upper2901ProjectionD11Device2_right rIL_upper2901ProjectionD11Device2_right 450 26 125 1997866 80660551 = (2563288, 125032996) := by decide +kernel
private theorem upper2901ProjectionD11Device2_right_4 : pluckerChunk 147 41 41 17 188 24 21 cML_upper2901ProjectionD11Device2_right rIL_upper2901ProjectionD11Device2_right 450 26 99 2563288 125032996 = (2824660, 152128282) := by decide +kernel
private theorem upper2901ProjectionD11Device2_right_5 : pluckerChunk 147 41 41 17 188 24 21 cML_upper2901ProjectionD11Device2_right rIL_upper2901ProjectionD11Device2_right 450 26 73 2824660 152128282 = (2851570, 155519559) := by decide +kernel
private theorem upper2901ProjectionD11Device2_right_6 : pluckerChunk 147 41 41 17 188 24 21 cML_upper2901ProjectionD11Device2_right rIL_upper2901ProjectionD11Device2_right 450 26 47 2851570 155519559 = (2851570, 155519559) := by decide +kernel
private theorem upper2901ProjectionD11Device2_right_7 : pluckerChunk 147 41 41 17 188 24 21 cML_upper2901ProjectionD11Device2_right rIL_upper2901ProjectionD11Device2_right 450 26 21 2851570 155519559 = (2851570, 155519559) := by decide +kernel
private theorem upper2901ProjectionD11Device2_right_8 : pluckerChunk 147 41 41 17 188 24 21 cML_upper2901ProjectionD11Device2_right rIL_upper2901ProjectionD11Device2_right 450 21 0 2851570 155519559 = (2851570, 155519559) := by decide +kernel
private theorem upper2901ProjectionD11Device2_right : pluckerUGFast 147 41 41 17 188 24 = (2851570, 155519559) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device2_right root_upper2901ProjectionD11Device2_right cm_upper2901ProjectionD11Device2_right rl_upper2901ProjectionD11Device2_right
  rw [show 41 + 188 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device2_right_0]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device2_right_1]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device2_right_2]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device2_right_3]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device2_right_4]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device2_right_5]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device2_right_6]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device2_right_7]
  exact upper2901ProjectionD11Device2_right_8
private def cML_upper2901ProjectionD11Device2_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_upper2901ProjectionD11Device2_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441]
private theorem cMF_upper2901ProjectionD11Device2_left : cFastB 41 41 17 188 41 41 = 450 := by decide +kernel
private theorem root_upper2901ProjectionD11Device2_left : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device2_left : buildCMid 41 41 17 188 (nmin (147 + 1) 41) 0 = cML_upper2901ProjectionD11Device2_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device2_left : buildRInf 17 450 200 1 = rIL_upper2901ProjectionD11Device2_left := by decide +kernel
private theorem upper2901ProjectionD11Device2_left_0 : pluckerChunk 147 41 41 17 188 17 21 cML_upper2901ProjectionD11Device2_left rIL_upper2901ProjectionD11Device2_left 450 26 203 0 0 = (205527, 4077114) := by decide +kernel
private theorem upper2901ProjectionD11Device2_left_1 : pluckerChunk 147 41 41 17 188 17 21 cML_upper2901ProjectionD11Device2_left rIL_upper2901ProjectionD11Device2_left 450 26 177 205527 4077114 = (1208062, 28769327) := by decide +kernel
private theorem upper2901ProjectionD11Device2_left_2 : pluckerChunk 147 41 41 17 188 17 21 cML_upper2901ProjectionD11Device2_left rIL_upper2901ProjectionD11Device2_left 450 26 151 1208062 28769327 = (2161274, 72239286) := by decide +kernel
private theorem upper2901ProjectionD11Device2_left_3 : pluckerChunk 147 41 41 17 188 17 21 cML_upper2901ProjectionD11Device2_left rIL_upper2901ProjectionD11Device2_left 450 26 125 2161274 72239286 = (2810286, 118581569) := by decide +kernel
private theorem upper2901ProjectionD11Device2_left_4 : pluckerChunk 147 41 41 17 188 17 21 cML_upper2901ProjectionD11Device2_left rIL_upper2901ProjectionD11Device2_left 450 26 99 2810286 118581569 = (3155098, 151977755) := by decide +kernel
private theorem upper2901ProjectionD11Device2_left_5 : pluckerChunk 147 41 41 17 188 17 21 cML_upper2901ProjectionD11Device2_left rIL_upper2901ProjectionD11Device2_left 450 26 73 3155098 151977755 = (3224061, 160246063) := by decide +kernel
private theorem upper2901ProjectionD11Device2_left_6 : pluckerChunk 147 41 41 17 188 17 21 cML_upper2901ProjectionD11Device2_left rIL_upper2901ProjectionD11Device2_left 450 26 47 3224061 160246063 = (3224061, 160246063) := by decide +kernel
private theorem upper2901ProjectionD11Device2_left_7 : pluckerChunk 147 41 41 17 188 17 21 cML_upper2901ProjectionD11Device2_left rIL_upper2901ProjectionD11Device2_left 450 26 21 3224061 160246063 = (3224061, 160246063) := by decide +kernel
private theorem upper2901ProjectionD11Device2_left_8 : pluckerChunk 147 41 41 17 188 17 21 cML_upper2901ProjectionD11Device2_left rIL_upper2901ProjectionD11Device2_left 450 21 0 3224061 160246063 = (3224061, 160246063) := by decide +kernel
private theorem upper2901ProjectionD11Device2_left : pluckerUGFast 147 41 41 17 188 17 = (3224061, 160246063) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device2_left root_upper2901ProjectionD11Device2_left cm_upper2901ProjectionD11Device2_left rl_upper2901ProjectionD11Device2_left
  rw [show 41 + 188 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device2_left_0]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device2_left_1]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device2_left_2]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device2_left_3]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device2_left_4]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device2_left_5]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device2_left_6]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device2_left_7]
  exact upper2901ProjectionD11Device2_left_8
theorem upper2901ProjectionD11Device2_ok : proved 2901 3100 upper2901ProjectionD11Device2 := by
  change skewCheck 2901 3100 25000000 17 ⟨107,147,41,41,17,24,321⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device2_count upper2901ProjectionD11Device2_rank upper2901ProjectionD11Device2_left upper2901ProjectionD11Device2_right (by decide +kernel)

def upper2901ProjectionD11Device3 : Device := ⟨⟨115,157,47,47,17,14,133⟩, 8500000, 17⟩
private theorem upper2901ProjectionD11Device3_count : triStatsFast 157 47 47 17 = (75051, 6743523, 2211642) := by decide +kernel
private theorem upper2901ProjectionD11Device3_rank_0 : triRankChunk 115 47 47 17 70 88 0 = 348615 := by decide +kernel
private theorem upper2901ProjectionD11Device3_rank_1 : triRankChunk 115 47 47 17 70 18 348615 = 2415267 := by decide +kernel
private theorem upper2901ProjectionD11Device3_rank_2 : triRankChunk 115 47 47 17 18 0 2415267 = 2531832 := by decide +kernel
private theorem upper2901ProjectionD11Device3_rank : triRankFastB 115 157 47 47 17 = 2531832 := by
  apply triRankFastB_of_chunk
  rw [show 157 + 1 = 70 + 88 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device3_rank_0]
  rw [show 88 = 70 + 18 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device3_rank_1]
  exact upper2901ProjectionD11Device3_rank_2
private def cML_upper2901ProjectionD11Device3_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_upper2901ProjectionD11Device3_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555]
private theorem cMF_upper2901ProjectionD11Device3_right : cFastB 47 47 17 204 47 47 = 558 := by decide +kernel
private theorem root_upper2901ProjectionD11Device3_right : Nat.sqrt 558 = 23 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device3_right : buildCMid 47 47 17 204 (nmin (157 + 1) 47) 0 = cML_upper2901ProjectionD11Device3_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device3_right : buildRInf 14 558 200 1 = rIL_upper2901ProjectionD11Device3_right := by decide +kernel
private theorem upper2901ProjectionD11Device3_right_0 : pluckerChunk 157 47 47 17 204 14 23 cML_upper2901ProjectionD11Device3_right rIL_upper2901ProjectionD11Device3_right 558 26 225 0 0 = (228004, 3838456) := by decide +kernel
private theorem upper2901ProjectionD11Device3_right_1 : pluckerChunk 157 47 47 17 204 14 23 cML_upper2901ProjectionD11Device3_right rIL_upper2901ProjectionD11Device3_right 558 26 199 228004 3838456 = (1453320, 28563188) := by decide +kernel
private theorem upper2901ProjectionD11Device3_right_2 : pluckerChunk 157 47 47 17 204 14 23 cML_upper2901ProjectionD11Device3_right rIL_upper2901ProjectionD11Device3_right 558 26 173 1453320 28563188 = (2860153, 80957400) := by decide +kernel
private theorem upper2901ProjectionD11Device3_right_3 : pluckerChunk 157 47 47 17 204 14 23 cML_upper2901ProjectionD11Device3_right rIL_upper2901ProjectionD11Device3_right 558 26 147 2860153 80957400 = (3890273, 145946779) := by decide +kernel
private theorem upper2901ProjectionD11Device3_right_4 : pluckerChunk 157 47 47 17 204 14 23 cML_upper2901ProjectionD11Device3_right rIL_upper2901ProjectionD11Device3_right 558 26 121 3890273 145946779 = (4543185, 203960514) := by decide +kernel
private theorem upper2901ProjectionD11Device3_right_5 : pluckerChunk 157 47 47 17 204 14 23 cML_upper2901ProjectionD11Device3_right rIL_upper2901ProjectionD11Device3_right 558 26 95 4543185 203960514 = (4820674, 235593619) := by decide +kernel
private theorem upper2901ProjectionD11Device3_right_6 : pluckerChunk 157 47 47 17 204 14 23 cML_upper2901ProjectionD11Device3_right rIL_upper2901ProjectionD11Device3_right 558 26 69 4820674 235593619 = (4843453, 238713667) := by decide +kernel
private theorem upper2901ProjectionD11Device3_right_7 : pluckerChunk 157 47 47 17 204 14 23 cML_upper2901ProjectionD11Device3_right rIL_upper2901ProjectionD11Device3_right 558 26 43 4843453 238713667 = (4843453, 238713667) := by decide +kernel
private theorem upper2901ProjectionD11Device3_right_8 : pluckerChunk 157 47 47 17 204 14 23 cML_upper2901ProjectionD11Device3_right rIL_upper2901ProjectionD11Device3_right 558 26 17 4843453 238713667 = (4843453, 238713667) := by decide +kernel
private theorem upper2901ProjectionD11Device3_right_9 : pluckerChunk 157 47 47 17 204 14 23 cML_upper2901ProjectionD11Device3_right rIL_upper2901ProjectionD11Device3_right 558 17 0 4843453 238713667 = (4843453, 238713667) := by decide +kernel
private theorem upper2901ProjectionD11Device3_right : pluckerUGFast 157 47 47 17 204 14 = (4843453, 238713667) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device3_right root_upper2901ProjectionD11Device3_right cm_upper2901ProjectionD11Device3_right rl_upper2901ProjectionD11Device3_right
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device3_right_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device3_right_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device3_right_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device3_right_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device3_right_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device3_right_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device3_right_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device3_right_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device3_right_8]
  exact upper2901ProjectionD11Device3_right_9
private def cML_upper2901ProjectionD11Device3_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_upper2901ProjectionD11Device3_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem cMF_upper2901ProjectionD11Device3_left : cFastB 47 47 17 204 47 47 = 558 := by decide +kernel
private theorem root_upper2901ProjectionD11Device3_left : Nat.sqrt 558 = 23 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device3_left : buildCMid 47 47 17 204 (nmin (157 + 1) 47) 0 = cML_upper2901ProjectionD11Device3_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device3_left : buildRInf 17 558 200 1 = rIL_upper2901ProjectionD11Device3_left := by decide +kernel
private theorem upper2901ProjectionD11Device3_left_0 : pluckerChunk 157 47 47 17 204 17 23 cML_upper2901ProjectionD11Device3_left rIL_upper2901ProjectionD11Device3_left 558 26 225 0 0 = (222817, 4419694) := by decide +kernel
private theorem upper2901ProjectionD11Device3_left_1 : pluckerChunk 157 47 47 17 204 17 23 cML_upper2901ProjectionD11Device3_left rIL_upper2901ProjectionD11Device3_left 558 26 199 222817 4419694 = (1416603, 32129302) := by decide +kernel
private theorem upper2901ProjectionD11Device3_left_2 : pluckerChunk 157 47 47 17 204 17 23 cML_upper2901ProjectionD11Device3_left rIL_upper2901ProjectionD11Device3_left 558 26 173 1416603 32129302 = (2773321, 87358163) := by decide +kernel
private theorem upper2901ProjectionD11Device3_left_3 : pluckerChunk 157 47 47 17 204 17 23 cML_upper2901ProjectionD11Device3_left rIL_upper2901ProjectionD11Device3_left 558 26 147 2773321 87358163 = (3752897, 152592332) := by decide +kernel
private theorem upper2901ProjectionD11Device3_left_4 : pluckerChunk 157 47 47 17 204 17 23 cML_upper2901ProjectionD11Device3_left rIL_upper2901ProjectionD11Device3_left 558 26 121 3752897 152592332 = (4355265, 208222569) := by decide +kernel
private theorem upper2901ProjectionD11Device3_left_5 : pluckerChunk 157 47 47 17 204 17 23 cML_upper2901ProjectionD11Device3_left rIL_upper2901ProjectionD11Device3_left 558 26 95 4355265 208222569 = (4584521, 235129091) := by decide +kernel
private theorem upper2901ProjectionD11Device3_left_6 : pluckerChunk 157 47 47 17 204 17 23 cML_upper2901ProjectionD11Device3_left rIL_upper2901ProjectionD11Device3_left 558 26 69 4584521 235129091 = (4595042, 236609472) := by decide +kernel
private theorem upper2901ProjectionD11Device3_left_7 : pluckerChunk 157 47 47 17 204 17 23 cML_upper2901ProjectionD11Device3_left rIL_upper2901ProjectionD11Device3_left 558 26 43 4595042 236609472 = (4595042, 236609472) := by decide +kernel
private theorem upper2901ProjectionD11Device3_left_8 : pluckerChunk 157 47 47 17 204 17 23 cML_upper2901ProjectionD11Device3_left rIL_upper2901ProjectionD11Device3_left 558 26 17 4595042 236609472 = (4595042, 236609472) := by decide +kernel
private theorem upper2901ProjectionD11Device3_left_9 : pluckerChunk 157 47 47 17 204 17 23 cML_upper2901ProjectionD11Device3_left rIL_upper2901ProjectionD11Device3_left 558 17 0 4595042 236609472 = (4595042, 236609472) := by decide +kernel
private theorem upper2901ProjectionD11Device3_left : pluckerUGFast 157 47 47 17 204 17 = (4595042, 236609472) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device3_left root_upper2901ProjectionD11Device3_left cm_upper2901ProjectionD11Device3_left rl_upper2901ProjectionD11Device3_left
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device3_left_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device3_left_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device3_left_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device3_left_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device3_left_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device3_left_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device3_left_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device3_left_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device3_left_8]
  exact upper2901ProjectionD11Device3_left_9
theorem upper2901ProjectionD11Device3_ok : proved 2901 3100 upper2901ProjectionD11Device3 := by
  change skewCheck 2901 3100 8500000 17 ⟨115,157,47,47,17,14,133⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device3_count upper2901ProjectionD11Device3_rank upper2901ProjectionD11Device3_left upper2901ProjectionD11Device3_right (by decide +kernel)

def upper2901ProjectionD11Device4 : Device := ⟨⟨104,142,42,42,15,13,137⟩, 8500000, 15⟩
private theorem upper2901ProjectionD11Device4_count : triStatsFast 142 42 42 15 = (54656, 4435088, 1435984) := by decide +kernel
private theorem upper2901ProjectionD11Device4_rank_0 : triRankChunk 104 42 42 15 70 73 0 = 312977 := by decide +kernel
private theorem upper2901ProjectionD11Device4_rank_1 : triRankChunk 104 42 42 15 70 3 312977 = 1671173 := by decide +kernel
private theorem upper2901ProjectionD11Device4_rank_2 : triRankChunk 104 42 42 15 3 0 1671173 = 1672198 := by decide +kernel
private theorem upper2901ProjectionD11Device4_rank : triRankFastB 104 142 42 42 15 = 1672198 := by
  apply triRankFastB_of_chunk
  rw [show 142 + 1 = 70 + 73 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device4_rank_0]
  rw [show 73 = 70 + 3 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device4_rank_1]
  exact upper2901ProjectionD11Device4_rank_2
private def cML_upper2901ProjectionD11Device4_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 343, 357, 370, 382, 393, 403, 412, 420, 427, 433, 438, 442, 445, 447]
private def rIL_upper2901ProjectionD11Device4_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429]
private theorem cMF_upper2901ProjectionD11Device4_right : cFastB 42 42 15 184 42 42 = 448 := by decide +kernel
private theorem root_upper2901ProjectionD11Device4_right : Nat.sqrt 448 = 21 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device4_right : buildCMid 42 42 15 184 (nmin (142 + 1) 42) 0 = cML_upper2901ProjectionD11Device4_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device4_right : buildRInf 13 448 200 1 = rIL_upper2901ProjectionD11Device4_right := by decide +kernel
private theorem upper2901ProjectionD11Device4_right_0 : pluckerChunk 142 42 42 15 184 13 21 cML_upper2901ProjectionD11Device4_right rIL_upper2901ProjectionD11Device4_right 448 26 200 0 0 = (203798, 3227664) := by decide +kernel
private theorem upper2901ProjectionD11Device4_right_1 : pluckerChunk 142 42 42 15 184 13 21 cML_upper2901ProjectionD11Device4_right rIL_upper2901ProjectionD11Device4_right 448 26 174 203798 3227664 = (1185310, 23287236) := by decide +kernel
private theorem upper2901ProjectionD11Device4_right_2 : pluckerChunk 142 42 42 15 184 13 21 cML_upper2901ProjectionD11Device4_right rIL_upper2901ProjectionD11Device4_right 448 26 148 1185310 23287236 = (2127909, 61614775) := by decide +kernel
private theorem upper2901ProjectionD11Device4_right_3 : pluckerChunk 142 42 42 15 184 13 21 cML_upper2901ProjectionD11Device4_right rIL_upper2901ProjectionD11Device4_right 448 26 122 2127909 61614775 = (2767665, 104135851) := by decide +kernel
private theorem upper2901ProjectionD11Device4_right_4 : pluckerChunk 142 42 42 15 184 13 21 cML_upper2901ProjectionD11Device4_right rIL_upper2901ProjectionD11Device4_right 448 26 96 2767665 104135851 = (3104573, 135102679) := by decide +kernel
private theorem upper2901ProjectionD11Device4_right_5 : pluckerChunk 142 42 42 15 184 13 21 cML_upper2901ProjectionD11Device4_right rIL_upper2901ProjectionD11Device4_right 448 26 70 3104573 135102679 = (3170483, 142688101) := by decide +kernel
private theorem upper2901ProjectionD11Device4_right_6 : pluckerChunk 142 42 42 15 184 13 21 cML_upper2901ProjectionD11Device4_right rIL_upper2901ProjectionD11Device4_right 448 26 44 3170483 142688101 = (3170483, 142688101) := by decide +kernel
private theorem upper2901ProjectionD11Device4_right_7 : pluckerChunk 142 42 42 15 184 13 21 cML_upper2901ProjectionD11Device4_right rIL_upper2901ProjectionD11Device4_right 448 26 18 3170483 142688101 = (3170483, 142688101) := by decide +kernel
private theorem upper2901ProjectionD11Device4_right_8 : pluckerChunk 142 42 42 15 184 13 21 cML_upper2901ProjectionD11Device4_right rIL_upper2901ProjectionD11Device4_right 448 18 0 3170483 142688101 = (3170483, 142688101) := by decide +kernel
private theorem upper2901ProjectionD11Device4_right : pluckerUGFast 142 42 42 15 184 13 = (3170483, 142688101) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device4_right root_upper2901ProjectionD11Device4_right cm_upper2901ProjectionD11Device4_right rl_upper2901ProjectionD11Device4_right
  rw [show 42 + 184 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device4_right_0]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device4_right_1]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device4_right_2]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device4_right_3]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device4_right_4]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device4_right_5]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device4_right_6]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device4_right_7]
  exact upper2901ProjectionD11Device4_right_8
private def cML_upper2901ProjectionD11Device4_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 343, 357, 370, 382, 393, 403, 412, 420, 427, 433, 438, 442, 445, 447]
private def rIL_upper2901ProjectionD11Device4_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424]
private theorem cMF_upper2901ProjectionD11Device4_left : cFastB 42 42 15 184 42 42 = 448 := by decide +kernel
private theorem root_upper2901ProjectionD11Device4_left : Nat.sqrt 448 = 21 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device4_left : buildCMid 42 42 15 184 (nmin (142 + 1) 42) 0 = cML_upper2901ProjectionD11Device4_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device4_left : buildRInf 15 448 200 1 = rIL_upper2901ProjectionD11Device4_left := by decide +kernel
private theorem upper2901ProjectionD11Device4_left_0 : pluckerChunk 142 42 42 15 184 15 21 cML_upper2901ProjectionD11Device4_left rIL_upper2901ProjectionD11Device4_left 448 26 200 0 0 = (200340, 3573660) := by decide +kernel
private theorem upper2901ProjectionD11Device4_left_1 : pluckerChunk 142 42 42 15 184 15 21 cML_upper2901ProjectionD11Device4_left rIL_upper2901ProjectionD11Device4_left 448 26 174 200340 3573660 = (1162161, 25225023) := by decide +kernel
private theorem upper2901ProjectionD11Device4_left_2 : pluckerChunk 142 42 42 15 184 15 21 cML_upper2901ProjectionD11Device4_left rIL_upper2901ProjectionD11Device4_left 448 26 148 1162161 25225023 = (2077829, 64584551) := by decide +kernel
private theorem upper2901ProjectionD11Device4_left_3 : pluckerChunk 142 42 42 15 184 15 21 cML_upper2901ProjectionD11Device4_left rIL_upper2901ProjectionD11Device4_left 448 26 122 2077829 64584551 = (2690649, 106737311) := by decide +kernel
private theorem upper2901ProjectionD11Device4_left_4 : pluckerChunk 142 42 42 15 184 15 21 cML_upper2901ProjectionD11Device4_left rIL_upper2901ProjectionD11Device4_left 448 26 96 2690649 106737311 = (3000626, 135935460) := by decide +kernel
private theorem upper2901ProjectionD11Device4_left_5 : pluckerChunk 142 42 42 15 184 15 21 cML_upper2901ProjectionD11Device4_left rIL_upper2901ProjectionD11Device4_left 448 26 70 3000626 135935460 = (3050445, 141768969) := by decide +kernel
private theorem upper2901ProjectionD11Device4_left_6 : pluckerChunk 142 42 42 15 184 15 21 cML_upper2901ProjectionD11Device4_left rIL_upper2901ProjectionD11Device4_left 448 26 44 3050445 141768969 = (3050445, 141768969) := by decide +kernel
private theorem upper2901ProjectionD11Device4_left_7 : pluckerChunk 142 42 42 15 184 15 21 cML_upper2901ProjectionD11Device4_left rIL_upper2901ProjectionD11Device4_left 448 26 18 3050445 141768969 = (3050445, 141768969) := by decide +kernel
private theorem upper2901ProjectionD11Device4_left_8 : pluckerChunk 142 42 42 15 184 15 21 cML_upper2901ProjectionD11Device4_left rIL_upper2901ProjectionD11Device4_left 448 18 0 3050445 141768969 = (3050445, 141768969) := by decide +kernel
private theorem upper2901ProjectionD11Device4_left : pluckerUGFast 142 42 42 15 184 15 = (3050445, 141768969) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device4_left root_upper2901ProjectionD11Device4_left cm_upper2901ProjectionD11Device4_left rl_upper2901ProjectionD11Device4_left
  rw [show 42 + 184 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device4_left_0]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device4_left_1]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device4_left_2]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device4_left_3]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device4_left_4]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device4_left_5]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device4_left_6]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device4_left_7]
  exact upper2901ProjectionD11Device4_left_8
theorem upper2901ProjectionD11Device4_ok : proved 2901 3100 upper2901ProjectionD11Device4 := by
  change skewCheck 2901 3100 8500000 15 ⟨104,142,42,42,15,13,137⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device4_count upper2901ProjectionD11Device4_rank upper2901ProjectionD11Device4_left upper2901ProjectionD11Device4_right (by decide +kernel)

def upper2901ProjectionD11Device5 : Device := ⟨⟨92,126,37,37,13,9,119⟩, 8500000, 13⟩
private theorem upper2901ProjectionD11Device5_count : triStatsFast 126 37 37 13 = (37975, 2731750, 876120) := by decide +kernel
private theorem upper2901ProjectionD11Device5_rank_0 : triRankChunk 92 37 37 13 70 57 0 = 276460 := by decide +kernel
private theorem upper2901ProjectionD11Device5_rank_1 : triRankChunk 92 37 37 13 57 0 276460 = 1026161 := by decide +kernel
private theorem upper2901ProjectionD11Device5_rank : triRankFastB 92 126 37 37 13 = 1026161 := by
  apply triRankFastB_of_chunk
  rw [show 126 + 1 = 70 + 57 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device5_rank_0]
  exact upper2901ProjectionD11Device5_rank_1
private def cML_upper2901ProjectionD11Device5_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 272, 284, 295, 305, 314, 322, 329, 335, 340, 344, 347, 349]
private def rIL_upper2901ProjectionD11Device5_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349]
private theorem cMF_upper2901ProjectionD11Device5_right : cFastB 37 37 13 163 37 37 = 350 := by decide +kernel
private theorem root_upper2901ProjectionD11Device5_right : Nat.sqrt 350 = 18 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device5_right : buildCMid 37 37 13 163 (nmin (126 + 1) 37) 0 = cML_upper2901ProjectionD11Device5_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device5_right : buildRInf 9 350 200 1 = rIL_upper2901ProjectionD11Device5_right := by decide +kernel
private theorem upper2901ProjectionD11Device5_right_0 : pluckerChunk 126 37 37 13 163 9 18 cML_upper2901ProjectionD11Device5_right rIL_upper2901ProjectionD11Device5_right 350 26 174 0 0 = (183050, 2167360) := by decide +kernel
private theorem upper2901ProjectionD11Device5_right_1 : pluckerChunk 126 37 37 13 163 9 18 cML_upper2901ProjectionD11Device5_right rIL_upper2901ProjectionD11Device5_right 350 26 148 183050 2167360 = (929618, 15637776) := by decide +kernel
private theorem upper2901ProjectionD11Device5_right_2 : pluckerChunk 126 37 37 13 163 9 18 cML_upper2901ProjectionD11Device5_right rIL_upper2901ProjectionD11Device5_right 350 26 122 929618 15637776 = (1544726, 40425279) := by decide +kernel
private theorem upper2901ProjectionD11Device5_right_3 : pluckerChunk 126 37 37 13 163 9 18 cML_upper2901ProjectionD11Device5_right rIL_upper2901ProjectionD11Device5_right 350 26 96 1544726 40425279 = (1923234, 65375698) := by decide +kernel
private theorem upper2901ProjectionD11Device5_right_4 : pluckerChunk 126 37 37 13 163 9 18 cML_upper2901ProjectionD11Device5_right rIL_upper2901ProjectionD11Device5_right 350 26 70 1923234 65375698 = (2066922, 78362580) := by decide +kernel
private theorem upper2901ProjectionD11Device5_right_5 : pluckerChunk 126 37 37 13 163 9 18 cML_upper2901ProjectionD11Device5_right rIL_upper2901ProjectionD11Device5_right 350 26 44 2066922 78362580 = (2072872, 79030351) := by decide +kernel
private theorem upper2901ProjectionD11Device5_right_6 : pluckerChunk 126 37 37 13 163 9 18 cML_upper2901ProjectionD11Device5_right rIL_upper2901ProjectionD11Device5_right 350 26 18 2072872 79030351 = (2072872, 79030351) := by decide +kernel
private theorem upper2901ProjectionD11Device5_right_7 : pluckerChunk 126 37 37 13 163 9 18 cML_upper2901ProjectionD11Device5_right rIL_upper2901ProjectionD11Device5_right 350 18 0 2072872 79030351 = (2072872, 79030351) := by decide +kernel
private theorem upper2901ProjectionD11Device5_right : pluckerUGFast 126 37 37 13 163 9 = (2072872, 79030351) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device5_right root_upper2901ProjectionD11Device5_right cm_upper2901ProjectionD11Device5_right rl_upper2901ProjectionD11Device5_right
  rw [show 37 + 163 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device5_right_0]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device5_right_1]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device5_right_2]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device5_right_3]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device5_right_4]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device5_right_5]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device5_right_6]
  exact upper2901ProjectionD11Device5_right_7
private def cML_upper2901ProjectionD11Device5_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 272, 284, 295, 305, 314, 322, 329, 335, 340, 344, 347, 349]
private def rIL_upper2901ProjectionD11Device5_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327]
private theorem cMF_upper2901ProjectionD11Device5_left : cFastB 37 37 13 163 37 37 = 350 := by decide +kernel
private theorem root_upper2901ProjectionD11Device5_left : Nat.sqrt 350 = 18 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device5_left : buildCMid 37 37 13 163 (nmin (126 + 1) 37) 0 = cML_upper2901ProjectionD11Device5_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device5_left : buildRInf 13 350 200 1 = rIL_upper2901ProjectionD11Device5_left := by decide +kernel
private theorem upper2901ProjectionD11Device5_left_0 : pluckerChunk 126 37 37 13 163 13 18 cML_upper2901ProjectionD11Device5_left rIL_upper2901ProjectionD11Device5_left 350 26 174 0 0 = (176134, 2790192) := by decide +kernel
private theorem upper2901ProjectionD11Device5_left_1 : pluckerChunk 126 37 37 13 163 13 18 cML_upper2901ProjectionD11Device5_left rIL_upper2901ProjectionD11Device5_left 350 26 148 176134 2790192 = (886936, 18701168) := by decide +kernel
private theorem upper2901ProjectionD11Device5_left_2 : pluckerChunk 126 37 37 13 163 13 18 cML_upper2901ProjectionD11Device5_left rIL_upper2901ProjectionD11Device5_left 350 26 122 886936 18701168 = (1457532, 44496483) := by decide +kernel
private theorem upper2901ProjectionD11Device5_left_3 : pluckerChunk 126 37 37 13 163 13 18 cML_upper2901ProjectionD11Device5_left rIL_upper2901ProjectionD11Device5_left 350 26 96 1457532 44496483 = (1791528, 68140090) := by decide +kernel
private theorem upper2901ProjectionD11Device5_left_4 : pluckerChunk 126 37 37 13 163 13 18 cML_upper2901ProjectionD11Device5_left rIL_upper2901ProjectionD11Device5_left 350 26 70 1791528 68140090 = (1894139, 77862825) := by decide +kernel
private theorem upper2901ProjectionD11Device5_left_5 : pluckerChunk 126 37 37 13 163 13 18 cML_upper2901ProjectionD11Device5_left rIL_upper2901ProjectionD11Device5_left 350 26 44 1894139 77862825 = (1894960, 77959797) := by decide +kernel
private theorem upper2901ProjectionD11Device5_left_6 : pluckerChunk 126 37 37 13 163 13 18 cML_upper2901ProjectionD11Device5_left rIL_upper2901ProjectionD11Device5_left 350 26 18 1894960 77959797 = (1894960, 77959797) := by decide +kernel
private theorem upper2901ProjectionD11Device5_left_7 : pluckerChunk 126 37 37 13 163 13 18 cML_upper2901ProjectionD11Device5_left rIL_upper2901ProjectionD11Device5_left 350 18 0 1894960 77959797 = (1894960, 77959797) := by decide +kernel
private theorem upper2901ProjectionD11Device5_left : pluckerUGFast 126 37 37 13 163 13 = (1894960, 77959797) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device5_left root_upper2901ProjectionD11Device5_left cm_upper2901ProjectionD11Device5_left rl_upper2901ProjectionD11Device5_left
  rw [show 37 + 163 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device5_left_0]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device5_left_1]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device5_left_2]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device5_left_3]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device5_left_4]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device5_left_5]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device5_left_6]
  exact upper2901ProjectionD11Device5_left_7
theorem upper2901ProjectionD11Device5_ok : proved 2901 3100 upper2901ProjectionD11Device5 := by
  change skewCheck 2901 3100 8500000 13 ⟨92,126,37,37,13,9,119⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device5_count upper2901ProjectionD11Device5_rank upper2901ProjectionD11Device5_left upper2901ProjectionD11Device5_right (by decide +kernel)

def upper2901ProjectionD11Device6 : Device := ⟨⟨79,108,31,31,11,6,110⟩, 8500000, 11⟩
private theorem upper2901ProjectionD11Device6_count : triStatsFast 108 31 31 11 = (23562, 1448832, 455818) := by decide +kernel
private theorem upper2901ProjectionD11Device6_rank_0 : triRankChunk 79 31 31 11 70 39 0 = 235415 := by decide +kernel
private theorem upper2901ProjectionD11Device6_rank_1 : triRankChunk 79 31 31 11 39 0 235415 = 550961 := by decide +kernel
private theorem upper2901ProjectionD11Device6_rank : triRankFastB 79 108 31 31 11 = 550961 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device6_rank_0]
  exact upper2901ProjectionD11Device6_rank_1
private def cML_upper2901ProjectionD11Device6_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_upper2901ProjectionD11Device6_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243]
private theorem cMF_upper2901ProjectionD11Device6_right : cFastB 31 31 11 139 31 31 = 252 := by decide +kernel
private theorem root_upper2901ProjectionD11Device6_right : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device6_right : buildCMid 31 31 11 139 (nmin (108 + 1) 31) 0 = cML_upper2901ProjectionD11Device6_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device6_right : buildRInf 6 252 200 1 = rIL_upper2901ProjectionD11Device6_right := by decide +kernel
private theorem upper2901ProjectionD11Device6_right_0 : pluckerChunk 108 31 31 11 139 6 15 cML_upper2901ProjectionD11Device6_right rIL_upper2901ProjectionD11Device6_right 252 26 144 0 0 = (156833, 1388803) := by decide +kernel
private theorem upper2901ProjectionD11Device6_right_1 : pluckerChunk 108 31 31 11 139 6 15 cML_upper2901ProjectionD11Device6_right rIL_upper2901ProjectionD11Device6_right 252 26 118 156833 1388803 = (640066, 9850393) := by decide +kernel
private theorem upper2901ProjectionD11Device6_right_2 : pluckerChunk 108 31 31 11 139 6 15 cML_upper2901ProjectionD11Device6_right rIL_upper2901ProjectionD11Device6_right 252 26 92 640066 9850393 = (973516, 23743753) := by decide +kernel
private theorem upper2901ProjectionD11Device6_right_3 : pluckerChunk 108 31 31 11 139 6 15 cML_upper2901ProjectionD11Device6_right rIL_upper2901ProjectionD11Device6_right 252 26 66 973516 23743753 = (1136615, 34619510) := by decide +kernel
private theorem upper2901ProjectionD11Device6_right_4 : pluckerChunk 108 31 31 11 139 6 15 cML_upper2901ProjectionD11Device6_right rIL_upper2901ProjectionD11Device6_right 252 26 40 1136615 34619510 = (1158415, 36539877) := by decide +kernel
private theorem upper2901ProjectionD11Device6_right_5 : pluckerChunk 108 31 31 11 139 6 15 cML_upper2901ProjectionD11Device6_right rIL_upper2901ProjectionD11Device6_right 252 26 14 1158415 36539877 = (1158415, 36539877) := by decide +kernel
private theorem upper2901ProjectionD11Device6_right_6 : pluckerChunk 108 31 31 11 139 6 15 cML_upper2901ProjectionD11Device6_right rIL_upper2901ProjectionD11Device6_right 252 14 0 1158415 36539877 = (1158415, 36539877) := by decide +kernel
private theorem upper2901ProjectionD11Device6_right : pluckerUGFast 108 31 31 11 139 6 = (1158415, 36539877) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device6_right root_upper2901ProjectionD11Device6_right cm_upper2901ProjectionD11Device6_right rl_upper2901ProjectionD11Device6_right
  rw [show 31 + 139 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device6_right_0]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device6_right_1]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device6_right_2]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device6_right_3]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device6_right_4]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device6_right_5]
  exact upper2901ProjectionD11Device6_right_6
private def cML_upper2901ProjectionD11Device6_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_upper2901ProjectionD11Device6_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem cMF_upper2901ProjectionD11Device6_left : cFastB 31 31 11 139 31 31 = 252 := by decide +kernel
private theorem root_upper2901ProjectionD11Device6_left : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device6_left : buildCMid 31 31 11 139 (nmin (108 + 1) 31) 0 = cML_upper2901ProjectionD11Device6_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device6_left : buildRInf 11 252 200 1 = rIL_upper2901ProjectionD11Device6_left := by decide +kernel
private theorem upper2901ProjectionD11Device6_left_0 : pluckerChunk 108 31 31 11 139 11 15 cML_upper2901ProjectionD11Device6_left rIL_upper2901ProjectionD11Device6_left 252 26 144 0 0 = (148203, 2053663) := by decide +kernel
private theorem upper2901ProjectionD11Device6_left_1 : pluckerChunk 108 31 31 11 139 11 15 cML_upper2901ProjectionD11Device6_left rIL_upper2901ProjectionD11Device6_left 252 26 118 148203 2053663 = (593919, 12442182) := by decide +kernel
private theorem upper2901ProjectionD11Device6_left_2 : pluckerChunk 108 31 31 11 139 11 15 cML_upper2901ProjectionD11Device6_left rIL_upper2901ProjectionD11Device6_left 252 26 92 593919 12442182 = (885301, 26448070) := by decide +kernel
private theorem upper2901ProjectionD11Device6_left_3 : pluckerChunk 108 31 31 11 139 11 15 cML_upper2901ProjectionD11Device6_left rIL_upper2901ProjectionD11Device6_left 252 26 66 885301 26448070 = (1006481, 35260635) := by decide +kernel
private theorem upper2901ProjectionD11Device6_left_4 : pluckerChunk 108 31 31 11 139 11 15 cML_upper2901ProjectionD11Device6_left rIL_upper2901ProjectionD11Device6_left 252 26 40 1006481 35260635 = (1012754, 35850298) := by decide +kernel
private theorem upper2901ProjectionD11Device6_left_5 : pluckerChunk 108 31 31 11 139 11 15 cML_upper2901ProjectionD11Device6_left rIL_upper2901ProjectionD11Device6_left 252 26 14 1012754 35850298 = (1012754, 35850298) := by decide +kernel
private theorem upper2901ProjectionD11Device6_left_6 : pluckerChunk 108 31 31 11 139 11 15 cML_upper2901ProjectionD11Device6_left rIL_upper2901ProjectionD11Device6_left 252 14 0 1012754 35850298 = (1012754, 35850298) := by decide +kernel
private theorem upper2901ProjectionD11Device6_left : pluckerUGFast 108 31 31 11 139 11 = (1012754, 35850298) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device6_left root_upper2901ProjectionD11Device6_left cm_upper2901ProjectionD11Device6_left rl_upper2901ProjectionD11Device6_left
  rw [show 31 + 139 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device6_left_0]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device6_left_1]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device6_left_2]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device6_left_3]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device6_left_4]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device6_left_5]
  exact upper2901ProjectionD11Device6_left_6
theorem upper2901ProjectionD11Device6_ok : proved 2901 3100 upper2901ProjectionD11Device6 := by
  change skewCheck 2901 3100 8500000 11 ⟨79,108,31,31,11,6,110⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device6_count upper2901ProjectionD11Device6_rank upper2901ProjectionD11Device6_left upper2901ProjectionD11Device6_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper2901ProjectionD11Device7 : Device := ⟨⟨68,93,27,27,9,4,107⟩, 8500000, 9⟩
private theorem upper2901ProjectionD11Device7_count : triStatsFast 93 27 27 9 = (15295, 810825, 254760) := by decide +kernel
private theorem upper2901ProjectionD11Device7_rank_0 : triRankChunk 68 27 27 9 70 24 0 = 204509 := by decide +kernel
private theorem upper2901ProjectionD11Device7_rank_1 : triRankChunk 68 27 27 9 24 0 204509 = 307829 := by decide +kernel
private theorem upper2901ProjectionD11Device7_rank : triRankFastB 68 93 27 27 9 = 307829 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device7_rank_0]
  exact upper2901ProjectionD11Device7_rank_1
private def cML_upper2901ProjectionD11Device7_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 145, 154, 162, 169, 175, 180, 184, 187, 189]
private def rIL_upper2901ProjectionD11Device7_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_upper2901ProjectionD11Device7_right : cFastB 27 27 9 120 27 27 = 190 := by decide +kernel
private theorem root_upper2901ProjectionD11Device7_right : Nat.sqrt 190 = 13 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device7_right : buildCMid 27 27 9 120 (nmin (93 + 1) 27) 0 = cML_upper2901ProjectionD11Device7_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device7_right : buildRInf 4 190 200 1 = rIL_upper2901ProjectionD11Device7_right := by decide +kernel
private theorem upper2901ProjectionD11Device7_right_0 : pluckerChunk 93 27 27 9 120 4 13 cML_upper2901ProjectionD11Device7_right rIL_upper2901ProjectionD11Device7_right 190 26 121 0 0 = (131895, 917510) := by decide +kernel
private theorem upper2901ProjectionD11Device7_right_1 : pluckerChunk 93 27 27 9 120 4 13 cML_upper2901ProjectionD11Device7_right rIL_upper2901ProjectionD11Device7_right 190 26 95 131895 917510 = (438650, 6330868) := by decide +kernel
private theorem upper2901ProjectionD11Device7_right_2 : pluckerChunk 93 27 27 9 120 4 13 cML_upper2901ProjectionD11Device7_right rIL_upper2901ProjectionD11Device7_right 190 26 69 438650 6330868 = (620130, 14020693) := by decide +kernel
private theorem upper2901ProjectionD11Device7_right_3 : pluckerChunk 93 27 27 9 120 4 13 cML_upper2901ProjectionD11Device7_right rIL_upper2901ProjectionD11Device7_right 190 26 43 620130 14020693 = (675839, 17678612) := by decide +kernel
private theorem upper2901ProjectionD11Device7_right_4 : pluckerChunk 93 27 27 9 120 4 13 cML_upper2901ProjectionD11Device7_right rIL_upper2901ProjectionD11Device7_right 190 26 17 675839 17678612 = (676265, 17715557) := by decide +kernel
private theorem upper2901ProjectionD11Device7_right_5 : pluckerChunk 93 27 27 9 120 4 13 cML_upper2901ProjectionD11Device7_right rIL_upper2901ProjectionD11Device7_right 190 17 0 676265 17715557 = (676265, 17715557) := by decide +kernel
private theorem upper2901ProjectionD11Device7_right : pluckerUGFast 93 27 27 9 120 4 = (676265, 17715557) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device7_right root_upper2901ProjectionD11Device7_right cm_upper2901ProjectionD11Device7_right rl_upper2901ProjectionD11Device7_right
  rw [show 27 + 120 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device7_right_0]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device7_right_1]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device7_right_2]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device7_right_3]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device7_right_4]
  exact upper2901ProjectionD11Device7_right_5
private def cML_upper2901ProjectionD11Device7_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 145, 154, 162, 169, 175, 180, 184, 187, 189]
private def rIL_upper2901ProjectionD11Device7_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189]
private theorem cMF_upper2901ProjectionD11Device7_left : cFastB 27 27 9 120 27 27 = 190 := by decide +kernel
private theorem root_upper2901ProjectionD11Device7_left : Nat.sqrt 190 = 13 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device7_left : buildCMid 27 27 9 120 (nmin (93 + 1) 27) 0 = cML_upper2901ProjectionD11Device7_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device7_left : buildRInf 9 190 200 1 = rIL_upper2901ProjectionD11Device7_left := by decide +kernel
private theorem upper2901ProjectionD11Device7_left_0 : pluckerChunk 93 27 27 9 120 9 13 cML_upper2901ProjectionD11Device7_left rIL_upper2901ProjectionD11Device7_left 190 26 121 0 0 = (123420, 1475960) := by decide +kernel
private theorem upper2901ProjectionD11Device7_left_1 : pluckerChunk 93 27 27 9 120 9 13 cML_upper2901ProjectionD11Device7_left rIL_upper2901ProjectionD11Device7_left 190 26 95 123420 1475960 = (398585, 8057154) := by decide +kernel
private theorem upper2901ProjectionD11Device7_left_2 : pluckerChunk 93 27 27 9 120 9 13 cML_upper2901ProjectionD11Device7_left rIL_upper2901ProjectionD11Device7_left 190 26 69 398585 8057154 = (546213, 15305135) := by decide +kernel
private theorem upper2901ProjectionD11Device7_left_3 : pluckerChunk 93 27 27 9 120 9 13 cML_upper2901ProjectionD11Device7_left rIL_upper2901ProjectionD11Device7_left 190 26 43 546213 15305135 = (574836, 17337182) := by decide +kernel
private theorem upper2901ProjectionD11Device7_left_4 : pluckerChunk 93 27 27 9 120 9 13 cML_upper2901ProjectionD11Device7_left rIL_upper2901ProjectionD11Device7_left 190 26 17 574836 17337182 = (574836, 17337182) := by decide +kernel
private theorem upper2901ProjectionD11Device7_left_5 : pluckerChunk 93 27 27 9 120 9 13 cML_upper2901ProjectionD11Device7_left rIL_upper2901ProjectionD11Device7_left 190 17 0 574836 17337182 = (574836, 17337182) := by decide +kernel
private theorem upper2901ProjectionD11Device7_left : pluckerUGFast 93 27 27 9 120 9 = (574836, 17337182) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device7_left root_upper2901ProjectionD11Device7_left cm_upper2901ProjectionD11Device7_left rl_upper2901ProjectionD11Device7_left
  rw [show 27 + 120 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device7_left_0]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device7_left_1]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device7_left_2]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device7_left_3]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device7_left_4]
  exact upper2901ProjectionD11Device7_left_5
theorem upper2901ProjectionD11Device7_ok : proved 2901 3100 upper2901ProjectionD11Device7 := by
  change skewCheck 2901 3100 8500000 9 ⟨68,93,27,27,9,4,107⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device7_count upper2901ProjectionD11Device7_rank upper2901ProjectionD11Device7_left upper2901ProjectionD11Device7_right (by decide +kernel)

def upper2901ProjectionD11Device8 : Device := ⟨⟨62,85,24,24,8,2,90⟩, 8500000, 8⟩
private theorem upper2901ProjectionD11Device8_count : triStatsFast 85 24 24 8 = (11322, 546771, 167580) := by decide +kernel
private theorem upper2901ProjectionD11Device8_rank_0 : triRankChunk 62 24 24 8 70 16 0 = 170967 := by decide +kernel
private theorem upper2901ProjectionD11Device8_rank_1 : triRankChunk 62 24 24 8 16 0 170967 = 208305 := by decide +kernel
private theorem upper2901ProjectionD11Device8_rank : triRankFastB 62 85 24 24 8 = 208305 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device8_rank_0]
  exact upper2901ProjectionD11Device8_rank_1
private def cML_upper2901ProjectionD11Device8_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 125, 132, 138, 143, 147, 150, 152]
private def rIL_upper2901ProjectionD11Device8_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147]
private theorem cMF_upper2901ProjectionD11Device8_right : cFastB 24 24 8 109 24 24 = 153 := by decide +kernel
private theorem root_upper2901ProjectionD11Device8_right : Nat.sqrt 153 = 12 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device8_right : buildCMid 24 24 8 109 (nmin (85 + 1) 24) 0 = cML_upper2901ProjectionD11Device8_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device8_right : buildRInf 2 153 200 1 = rIL_upper2901ProjectionD11Device8_right := by decide +kernel
private theorem upper2901ProjectionD11Device8_right_0 : pluckerChunk 85 24 24 8 109 2 12 cML_upper2901ProjectionD11Device8_right rIL_upper2901ProjectionD11Device8_right 153 26 107 0 0 = (118490, 600319) := by decide +kernel
private theorem upper2901ProjectionD11Device8_right_1 : pluckerChunk 85 24 24 8 109 2 12 cML_upper2901ProjectionD11Device8_right rIL_upper2901ProjectionD11Device8_right 153 26 81 118490 600319 = (342452, 4384838) := by decide +kernel
private theorem upper2901ProjectionD11Device8_right_2 : pluckerChunk 85 24 24 8 109 2 12 cML_upper2901ProjectionD11Device8_right rIL_upper2901ProjectionD11Device8_right 153 26 55 342452 4384838 = (464769, 9456983) := by decide +kernel
private theorem upper2901ProjectionD11Device8_right_3 : pluckerChunk 85 24 24 8 109 2 12 cML_upper2901ProjectionD11Device8_right rIL_upper2901ProjectionD11Device8_right 153 26 29 464769 9456983 = (490968, 11114380) := by decide +kernel
private theorem upper2901ProjectionD11Device8_right_4 : pluckerChunk 85 24 24 8 109 2 12 cML_upper2901ProjectionD11Device8_right rIL_upper2901ProjectionD11Device8_right 153 26 3 490968 11114380 = (490968, 11114380) := by decide +kernel
private theorem upper2901ProjectionD11Device8_right_5 : pluckerChunk 85 24 24 8 109 2 12 cML_upper2901ProjectionD11Device8_right rIL_upper2901ProjectionD11Device8_right 153 3 0 490968 11114380 = (490968, 11114380) := by decide +kernel
private theorem upper2901ProjectionD11Device8_right : pluckerUGFast 85 24 24 8 109 2 = (490968, 11114380) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device8_right root_upper2901ProjectionD11Device8_right cm_upper2901ProjectionD11Device8_right rl_upper2901ProjectionD11Device8_right
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device8_right_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device8_right_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device8_right_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device8_right_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device8_right_4]
  exact upper2901ProjectionD11Device8_right_5
private def cML_upper2901ProjectionD11Device8_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 125, 132, 138, 143, 147, 150, 152]
private def rIL_upper2901ProjectionD11Device8_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148]
private theorem cMF_upper2901ProjectionD11Device8_left : cFastB 24 24 8 109 24 24 = 153 := by decide +kernel
private theorem root_upper2901ProjectionD11Device8_left : Nat.sqrt 153 = 12 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device8_left : buildCMid 24 24 8 109 (nmin (85 + 1) 24) 0 = cML_upper2901ProjectionD11Device8_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device8_left : buildRInf 8 153 200 1 = rIL_upper2901ProjectionD11Device8_left := by decide +kernel
private theorem upper2901ProjectionD11Device8_left_0 : pluckerChunk 85 24 24 8 109 8 12 cML_upper2901ProjectionD11Device8_left rIL_upper2901ProjectionD11Device8_left 153 26 107 0 0 = (108514, 1205941) := by decide +kernel
private theorem upper2901ProjectionD11Device8_left_1 : pluckerChunk 85 24 24 8 109 8 12 cML_upper2901ProjectionD11Device8_left rIL_upper2901ProjectionD11Device8_left 153 26 81 108514 1205941 = (298532, 6001671) := by decide +kernel
private theorem upper2901ProjectionD11Device8_left_2 : pluckerChunk 85 24 24 8 109 8 12 cML_upper2901ProjectionD11Device8_left rIL_upper2901ProjectionD11Device8_left 153 26 55 298532 6001671 = (385151, 10335592) := by decide +kernel
private theorem upper2901ProjectionD11Device8_left_3 : pluckerChunk 85 24 24 8 109 8 12 cML_upper2901ProjectionD11Device8_left rIL_upper2901ProjectionD11Device8_left 153 26 29 385151 10335592 = (392046, 10821735) := by decide +kernel
private theorem upper2901ProjectionD11Device8_left_4 : pluckerChunk 85 24 24 8 109 8 12 cML_upper2901ProjectionD11Device8_left rIL_upper2901ProjectionD11Device8_left 153 26 3 392046 10821735 = (392046, 10821735) := by decide +kernel
private theorem upper2901ProjectionD11Device8_left_5 : pluckerChunk 85 24 24 8 109 8 12 cML_upper2901ProjectionD11Device8_left rIL_upper2901ProjectionD11Device8_left 153 3 0 392046 10821735 = (392046, 10821735) := by decide +kernel
private theorem upper2901ProjectionD11Device8_left : pluckerUGFast 85 24 24 8 109 8 = (392046, 10821735) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device8_left root_upper2901ProjectionD11Device8_left cm_upper2901ProjectionD11Device8_left rl_upper2901ProjectionD11Device8_left
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device8_left_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device8_left_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device8_left_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device8_left_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device8_left_4]
  exact upper2901ProjectionD11Device8_left_5
theorem upper2901ProjectionD11Device8_ok : proved 2901 3100 upper2901ProjectionD11Device8 := by
  change skewCheck 2901 3100 8500000 8 ⟨62,85,24,24,8,2,90⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device8_count upper2901ProjectionD11Device8_rank upper2901ProjectionD11Device8_left upper2901ProjectionD11Device8_right (by decide +kernel)

def upper2901ProjectionD11Device9 : Device := ⟨⟨105,144,40,40,16,24,341⟩, 25000000, 16⟩
private theorem upper2901ProjectionD11Device9_count : triStatsFast 144 40 40 16 = (53125, 4340100, 1353200) := by decide +kernel
private theorem upper2901ProjectionD11Device9_rank_0 : triRankChunk 105 40 40 16 70 75 0 = 275458 := by decide +kernel
private theorem upper2901ProjectionD11Device9_rank_1 : triRankChunk 105 40 40 16 70 5 275458 = 1644019 := by decide +kernel
private theorem upper2901ProjectionD11Device9_rank_2 : triRankChunk 105 40 40 16 5 0 1644019 = 1647589 := by decide +kernel
private theorem upper2901ProjectionD11Device9_rank : triRankFastB 105 144 40 40 16 = 1647589 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 70 + 75 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device9_rank_0]
  rw [show 75 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device9_rank_1]
  exact upper2901ProjectionD11Device9_rank_2
private def cML_upper2901ProjectionD11Device9_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 305, 320, 334, 347, 359, 370, 380, 389, 397, 404, 410, 415, 419, 422, 424]
private def rIL_upper2901ProjectionD11Device9_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397]
private theorem cMF_upper2901ProjectionD11Device9_right : cFastB 40 40 16 184 40 40 = 425 := by decide +kernel
private theorem root_upper2901ProjectionD11Device9_right : Nat.sqrt 425 = 20 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device9_right : buildCMid 40 40 16 184 (nmin (144 + 1) 40) 0 = cML_upper2901ProjectionD11Device9_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device9_right : buildRInf 24 425 200 1 = rIL_upper2901ProjectionD11Device9_right := by decide +kernel
private theorem upper2901ProjectionD11Device9_right_0 : pluckerChunk 144 40 40 16 184 24 20 cML_upper2901ProjectionD11Device9_right rIL_upper2901ProjectionD11Device9_right 425 26 198 0 0 = (188237, 5052193) := by decide +kernel
private theorem upper2901ProjectionD11Device9_right_1 : pluckerChunk 144 40 40 16 184 24 20 cML_upper2901ProjectionD11Device9_right rIL_upper2901ProjectionD11Device9_right 425 26 172 188237 5052193 = (1064378, 33172143) := by decide +kernel
private theorem upper2901ProjectionD11Device9_right_2 : pluckerChunk 144 40 40 16 184 24 20 cML_upper2901ProjectionD11Device9_right rIL_upper2901ProjectionD11Device9_right 425 26 146 1064378 33172143 = (1847407, 75185907) := by decide +kernel
private theorem upper2901ProjectionD11Device9_right_3 : pluckerChunk 144 40 40 16 184 24 20 cML_upper2901ProjectionD11Device9_right rIL_upper2901ProjectionD11Device9_right 425 26 120 1847407 75185907 = (2343136, 114534879) := by decide +kernel
private theorem upper2901ProjectionD11Device9_right_4 : pluckerChunk 144 40 40 16 184 24 20 cML_upper2901ProjectionD11Device9_right rIL_upper2901ProjectionD11Device9_right 425 26 94 2343136 114534879 = (2552190, 136347117) := by decide +kernel
private theorem upper2901ProjectionD11Device9_right_5 : pluckerChunk 144 40 40 16 184 24 20 cML_upper2901ProjectionD11Device9_right rIL_upper2901ProjectionD11Device9_right 425 26 68 2552190 136347117 = (2565532, 138036717) := by decide +kernel
private theorem upper2901ProjectionD11Device9_right_6 : pluckerChunk 144 40 40 16 184 24 20 cML_upper2901ProjectionD11Device9_right rIL_upper2901ProjectionD11Device9_right 425 26 42 2565532 138036717 = (2565532, 138036717) := by decide +kernel
private theorem upper2901ProjectionD11Device9_right_7 : pluckerChunk 144 40 40 16 184 24 20 cML_upper2901ProjectionD11Device9_right rIL_upper2901ProjectionD11Device9_right 425 26 16 2565532 138036717 = (2565532, 138036717) := by decide +kernel
private theorem upper2901ProjectionD11Device9_right_8 : pluckerChunk 144 40 40 16 184 24 20 cML_upper2901ProjectionD11Device9_right rIL_upper2901ProjectionD11Device9_right 425 16 0 2565532 138036717 = (2565532, 138036717) := by decide +kernel
private theorem upper2901ProjectionD11Device9_right : pluckerUGFast 144 40 40 16 184 24 = (2565532, 138036717) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device9_right root_upper2901ProjectionD11Device9_right cm_upper2901ProjectionD11Device9_right rl_upper2901ProjectionD11Device9_right
  rw [show 40 + 184 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device9_right_0]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device9_right_1]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device9_right_2]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device9_right_3]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device9_right_4]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device9_right_5]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device9_right_6]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device9_right_7]
  exact upper2901ProjectionD11Device9_right_8
private def cML_upper2901ProjectionD11Device9_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 305, 320, 334, 347, 359, 370, 380, 389, 397, 404, 410, 415, 419, 422, 424]
private def rIL_upper2901ProjectionD11Device9_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404]
private theorem cMF_upper2901ProjectionD11Device9_left : cFastB 40 40 16 184 40 40 = 425 := by decide +kernel
private theorem root_upper2901ProjectionD11Device9_left : Nat.sqrt 425 = 20 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device9_left : buildCMid 40 40 16 184 (nmin (144 + 1) 40) 0 = cML_upper2901ProjectionD11Device9_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device9_left : buildRInf 16 425 200 1 = rIL_upper2901ProjectionD11Device9_left := by decide +kernel
private theorem upper2901ProjectionD11Device9_left_0 : pluckerChunk 144 40 40 16 184 16 20 cML_upper2901ProjectionD11Device9_left rIL_upper2901ProjectionD11Device9_left 425 26 198 0 0 = (202069, 3806529) := by decide +kernel
private theorem upper2901ProjectionD11Device9_left_1 : pluckerChunk 144 40 40 16 184 16 20 cML_upper2901ProjectionD11Device9_left rIL_upper2901ProjectionD11Device9_left 425 26 172 202069 3806529 = (1153253, 26655280) := by decide +kernel
private theorem upper2901ProjectionD11Device9_left_2 : pluckerChunk 144 40 40 16 184 16 20 cML_upper2901ProjectionD11Device9_left rIL_upper2901ProjectionD11Device9_left 425 26 146 1153253 26655280 = (2026684, 66404574) := by decide +kernel
private theorem upper2901ProjectionD11Device9_left_3 : pluckerChunk 144 40 40 16 184 16 20 cML_upper2901ProjectionD11Device9_left rIL_upper2901ProjectionD11Device9_left 425 26 120 2026684 66404574 = (2612815, 108189980) := by decide +kernel
private theorem upper2901ProjectionD11Device9_left_4 : pluckerChunk 144 40 40 16 184 16 20 cML_upper2901ProjectionD11Device9_left rIL_upper2901ProjectionD11Device9_left 425 26 94 2612815 108189980 = (2911647, 137071883) := by decide +kernel
private theorem upper2901ProjectionD11Device9_left_5 : pluckerChunk 144 40 40 16 184 16 20 cML_upper2901ProjectionD11Device9_left rIL_upper2901ProjectionD11Device9_left 425 26 68 2911647 137071883 = (2960713, 142924787) := by decide +kernel
private theorem upper2901ProjectionD11Device9_left_6 : pluckerChunk 144 40 40 16 184 16 20 cML_upper2901ProjectionD11Device9_left rIL_upper2901ProjectionD11Device9_left 425 26 42 2960713 142924787 = (2960713, 142924787) := by decide +kernel
private theorem upper2901ProjectionD11Device9_left_7 : pluckerChunk 144 40 40 16 184 16 20 cML_upper2901ProjectionD11Device9_left rIL_upper2901ProjectionD11Device9_left 425 26 16 2960713 142924787 = (2960713, 142924787) := by decide +kernel
private theorem upper2901ProjectionD11Device9_left_8 : pluckerChunk 144 40 40 16 184 16 20 cML_upper2901ProjectionD11Device9_left rIL_upper2901ProjectionD11Device9_left 425 16 0 2960713 142924787 = (2960713, 142924787) := by decide +kernel
private theorem upper2901ProjectionD11Device9_left : pluckerUGFast 144 40 40 16 184 16 = (2960713, 142924787) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device9_left root_upper2901ProjectionD11Device9_left cm_upper2901ProjectionD11Device9_left rl_upper2901ProjectionD11Device9_left
  rw [show 40 + 184 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device9_left_0]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device9_left_1]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device9_left_2]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device9_left_3]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device9_left_4]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device9_left_5]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device9_left_6]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device9_left_7]
  exact upper2901ProjectionD11Device9_left_8
theorem upper2901ProjectionD11Device9_ok : proved 2901 3100 upper2901ProjectionD11Device9 := by
  change skewCheck 2901 3100 25000000 16 ⟨105,144,40,40,16,24,341⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device9_count upper2901ProjectionD11Device9_rank upper2901ProjectionD11Device9_left upper2901ProjectionD11Device9_right (by decide +kernel)

def upper2901ProjectionD11Device10 : Device := ⟨⟨89,122,35,35,12,15,217⟩, 8500000, 12⟩
private theorem upper2901ProjectionD11Device10_count : triStatsFast 122 35 35 12 = (32916, 2286232, 715806) := by decide +kernel
private theorem upper2901ProjectionD11Device10_rank_0 : triRankChunk 89 35 35 12 70 53 0 = 252797 := by decide +kernel
private theorem upper2901ProjectionD11Device10_rank_1 : triRankChunk 89 35 35 12 53 0 252797 = 863329 := by decide +kernel
private theorem upper2901ProjectionD11Device10_rank : triRankFastB 89 122 35 35 12 = 863329 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device10_rank_0]
  exact upper2901ProjectionD11Device10_rank_1
private def cML_upper2901ProjectionD11Device10_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_upper2901ProjectionD11Device10_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290]
private theorem cMF_upper2901ProjectionD11Device10_right : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_upper2901ProjectionD11Device10_right : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device10_right : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_upper2901ProjectionD11Device10_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device10_right : buildRInf 15 312 200 1 = rIL_upper2901ProjectionD11Device10_right := by decide +kernel
private theorem upper2901ProjectionD11Device10_right_0 : pluckerChunk 122 35 35 12 157 15 17 cML_upper2901ProjectionD11Device10_right rIL_upper2901ProjectionD11Device10_right 312 26 166 0 0 = (165760, 2957660) := by decide +kernel
private theorem upper2901ProjectionD11Device10_right_1 : pluckerChunk 122 35 35 12 157 15 17 cML_upper2901ProjectionD11Device10_right rIL_upper2901ProjectionD11Device10_right 312 26 140 165760 2957660 = (771471, 18376450) := by decide +kernel
private theorem upper2901ProjectionD11Device10_right_2 : pluckerChunk 122 35 35 12 157 15 17 cML_upper2901ProjectionD11Device10_right rIL_upper2901ProjectionD11Device10_right 312 26 114 771471 18376450 = (1222961, 40576524) := by decide +kernel
private theorem upper2901ProjectionD11Device10_right_3 : pluckerChunk 122 35 35 12 157 15 17 cML_upper2901ProjectionD11Device10_right rIL_upper2901ProjectionD11Device10_right 312 26 88 1222961 40576524 = (1463539, 58519150) := by decide +kernel
private theorem upper2901ProjectionD11Device10_right_4 : pluckerChunk 122 35 35 12 157 15 17 cML_upper2901ProjectionD11Device10_right rIL_upper2901ProjectionD11Device10_right 312 26 62 1463539 58519150 = (1510531, 63085695) := by decide +kernel
private theorem upper2901ProjectionD11Device10_right_5 : pluckerChunk 122 35 35 12 157 15 17 cML_upper2901ProjectionD11Device10_right rIL_upper2901ProjectionD11Device10_right 312 26 36 1510531 63085695 = (1510531, 63085695) := by decide +kernel
private theorem upper2901ProjectionD11Device10_right_6 : pluckerChunk 122 35 35 12 157 15 17 cML_upper2901ProjectionD11Device10_right rIL_upper2901ProjectionD11Device10_right 312 26 10 1510531 63085695 = (1510531, 63085695) := by decide +kernel
private theorem upper2901ProjectionD11Device10_right_7 : pluckerChunk 122 35 35 12 157 15 17 cML_upper2901ProjectionD11Device10_right rIL_upper2901ProjectionD11Device10_right 312 10 0 1510531 63085695 = (1510531, 63085695) := by decide +kernel
private theorem upper2901ProjectionD11Device10_right : pluckerUGFast 122 35 35 12 157 15 = (1510531, 63085695) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device10_right root_upper2901ProjectionD11Device10_right cm_upper2901ProjectionD11Device10_right rl_upper2901ProjectionD11Device10_right
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device10_right_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device10_right_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device10_right_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device10_right_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device10_right_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device10_right_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device10_right_6]
  exact upper2901ProjectionD11Device10_right_7
private def cML_upper2901ProjectionD11Device10_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_upper2901ProjectionD11Device10_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem cMF_upper2901ProjectionD11Device10_left : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_upper2901ProjectionD11Device10_left : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device10_left : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_upper2901ProjectionD11Device10_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device10_left : buildRInf 12 312 200 1 = rIL_upper2901ProjectionD11Device10_left := by decide +kernel
private theorem upper2901ProjectionD11Device10_left_0 : pluckerChunk 122 35 35 12 157 12 17 cML_upper2901ProjectionD11Device10_left rIL_upper2901ProjectionD11Device10_left 312 26 166 0 0 = (170947, 2537219) := by decide +kernel
private theorem upper2901ProjectionD11Device10_left_1 : pluckerChunk 122 35 35 12 157 12 17 cML_upper2901ProjectionD11Device10_left rIL_upper2901ProjectionD11Device10_left 312 26 140 170947 2537219 = (800363, 16587923) := by decide +kernel
private theorem upper2901ProjectionD11Device10_left_2 : pluckerChunk 122 35 35 12 157 12 17 cML_upper2901ProjectionD11Device10_left rIL_upper2901ProjectionD11Device10_left 312 26 114 800363 16587923 = (1278295, 38538033) := by decide +kernel
private theorem upper2901ProjectionD11Device10_left_3 : pluckerChunk 122 35 35 12 157 12 17 cML_upper2901ProjectionD11Device10_left rIL_upper2901ProjectionD11Device10_left 312 26 88 1278295 38538033 = (1545315, 57605679) := by decide +kernel
private theorem upper2901ProjectionD11Device10_left_4 : pluckerChunk 122 35 35 12 157 12 17 cML_upper2901ProjectionD11Device10_left rIL_upper2901ProjectionD11Device10_left 312 26 62 1545315 57605679 = (1611297, 63847003) := by decide +kernel
private theorem upper2901ProjectionD11Device10_left_5 : pluckerChunk 122 35 35 12 157 12 17 cML_upper2901ProjectionD11Device10_left rIL_upper2901ProjectionD11Device10_left 312 26 36 1611297 63847003 = (1611314, 63849041) := by decide +kernel
private theorem upper2901ProjectionD11Device10_left_6 : pluckerChunk 122 35 35 12 157 12 17 cML_upper2901ProjectionD11Device10_left rIL_upper2901ProjectionD11Device10_left 312 26 10 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem upper2901ProjectionD11Device10_left_7 : pluckerChunk 122 35 35 12 157 12 17 cML_upper2901ProjectionD11Device10_left rIL_upper2901ProjectionD11Device10_left 312 10 0 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem upper2901ProjectionD11Device10_left : pluckerUGFast 122 35 35 12 157 12 = (1611314, 63849041) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device10_left root_upper2901ProjectionD11Device10_left cm_upper2901ProjectionD11Device10_left rl_upper2901ProjectionD11Device10_left
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device10_left_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device10_left_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device10_left_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device10_left_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device10_left_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device10_left_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device10_left_6]
  exact upper2901ProjectionD11Device10_left_7
theorem upper2901ProjectionD11Device10_ok : proved 2901 3100 upper2901ProjectionD11Device10 := by
  change skewCheck 2901 3100 8500000 12 ⟨89,122,35,35,12,15,217⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device10_count upper2901ProjectionD11Device10_rank upper2901ProjectionD11Device10_left upper2901ProjectionD11Device10_right (by decide +kernel)

def upper2901ProjectionD11Device11 : Device := ⟨⟨81,111,32,32,11,10,161⟩, 8500000, 11⟩
private theorem upper2901ProjectionD11Device11_count : triStatsFast 111 32 32 11 = (25344, 1602458, 503668) := by decide +kernel
private theorem upper2901ProjectionD11Device11_rank_0 : triRankChunk 81 32 32 11 70 42 0 = 238039 := by decide +kernel
private theorem upper2901ProjectionD11Device11_rank_1 : triRankChunk 81 32 32 11 42 0 238039 = 605285 := by decide +kernel
private theorem upper2901ProjectionD11Device11_rank : triRankFastB 81 111 32 32 11 = 605285 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device11_rank_0]
  exact upper2901ProjectionD11Device11_rank_1
private def cML_upper2901ProjectionD11Device11_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_upper2901ProjectionD11Device11_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255]
private theorem cMF_upper2901ProjectionD11Device11_right : cFastB 32 32 11 143 32 32 = 264 := by decide +kernel
private theorem root_upper2901ProjectionD11Device11_right : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device11_right : buildCMid 32 32 11 143 (nmin (111 + 1) 32) 0 = cML_upper2901ProjectionD11Device11_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device11_right : buildRInf 10 264 200 1 = rIL_upper2901ProjectionD11Device11_right := by decide +kernel
private theorem upper2901ProjectionD11Device11_right_0 : pluckerChunk 111 32 32 11 143 10 16 cML_upper2901ProjectionD11Device11_right rIL_upper2901ProjectionD11Device11_right 264 26 149 0 0 = (155107, 1994000) := by decide +kernel
private theorem upper2901ProjectionD11Device11_right_1 : pluckerChunk 111 32 32 11 143 10 16 cML_upper2901ProjectionD11Device11_right rIL_upper2901ProjectionD11Device11_right 264 26 123 155107 1994000 = (645783, 12651678) := by decide +kernel
private theorem upper2901ProjectionD11Device11_right_2 : pluckerChunk 111 32 32 11 143 10 16 cML_upper2901ProjectionD11Device11_right rIL_upper2901ProjectionD11Device11_right 264 26 97 645783 12651678 = (981859, 28169778) := by decide +kernel
private theorem upper2901ProjectionD11Device11_right_3 : pluckerChunk 111 32 32 11 143 10 16 cML_upper2901ProjectionD11Device11_right rIL_upper2901ProjectionD11Device11_right 264 26 71 981859 28169778 = (1139476, 39391526) := by decide +kernel
private theorem upper2901ProjectionD11Device11_right_4 : pluckerChunk 111 32 32 11 143 10 16 cML_upper2901ProjectionD11Device11_right rIL_upper2901ProjectionD11Device11_right 264 26 45 1139476 39391526 = (1155703, 40895186) := by decide +kernel
private theorem upper2901ProjectionD11Device11_right_5 : pluckerChunk 111 32 32 11 143 10 16 cML_upper2901ProjectionD11Device11_right rIL_upper2901ProjectionD11Device11_right 264 26 19 1155703 40895186 = (1155703, 40895186) := by decide +kernel
private theorem upper2901ProjectionD11Device11_right_6 : pluckerChunk 111 32 32 11 143 10 16 cML_upper2901ProjectionD11Device11_right rIL_upper2901ProjectionD11Device11_right 264 19 0 1155703 40895186 = (1155703, 40895186) := by decide +kernel
private theorem upper2901ProjectionD11Device11_right : pluckerUGFast 111 32 32 11 143 10 = (1155703, 40895186) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device11_right root_upper2901ProjectionD11Device11_right cm_upper2901ProjectionD11Device11_right rl_upper2901ProjectionD11Device11_right
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device11_right_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device11_right_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device11_right_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device11_right_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device11_right_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device11_right_5]
  exact upper2901ProjectionD11Device11_right_6
private def cML_upper2901ProjectionD11Device11_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_upper2901ProjectionD11Device11_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem cMF_upper2901ProjectionD11Device11_left : cFastB 32 32 11 143 32 32 = 264 := by decide +kernel
private theorem root_upper2901ProjectionD11Device11_left : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device11_left : buildCMid 32 32 11 143 (nmin (111 + 1) 32) 0 = cML_upper2901ProjectionD11Device11_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device11_left : buildRInf 11 264 200 1 = rIL_upper2901ProjectionD11Device11_left := by decide +kernel
private theorem upper2901ProjectionD11Device11_left_0 : pluckerChunk 111 32 32 11 143 11 16 cML_upper2901ProjectionD11Device11_left rIL_upper2901ProjectionD11Device11_left 264 26 149 0 0 = (153381, 2125246) := by decide +kernel
private theorem upper2901ProjectionD11Device11_left_1 : pluckerChunk 111 32 32 11 143 11 16 cML_upper2901ProjectionD11Device11_left rIL_upper2901ProjectionD11Device11_left 264 26 123 153381 2125246 = (636729, 13153888) := by decide +kernel
private theorem upper2901ProjectionD11Device11_left_2 : pluckerChunk 111 32 32 11 143 11 16 cML_upper2901ProjectionD11Device11_left rIL_upper2901ProjectionD11Device11_left 264 26 97 636729 13153888 = (964771, 28683402) := by decide +kernel
private theorem upper2901ProjectionD11Device11_left_3 : pluckerChunk 111 32 32 11 143 11 16 cML_upper2901ProjectionD11Device11_left rIL_upper2901ProjectionD11Device11_left 264 26 71 964771 28683402 = (1114365, 39499632) := by decide +kernel
private theorem upper2901ProjectionD11Device11_left_4 : pluckerChunk 111 32 32 11 143 11 16 cML_upper2901ProjectionD11Device11_left rIL_upper2901ProjectionD11Device11_left 264 26 45 1114365 39499632 = (1127483, 40729140) := by decide +kernel
private theorem upper2901ProjectionD11Device11_left_5 : pluckerChunk 111 32 32 11 143 11 16 cML_upper2901ProjectionD11Device11_left rIL_upper2901ProjectionD11Device11_left 264 26 19 1127483 40729140 = (1127483, 40729140) := by decide +kernel
private theorem upper2901ProjectionD11Device11_left_6 : pluckerChunk 111 32 32 11 143 11 16 cML_upper2901ProjectionD11Device11_left rIL_upper2901ProjectionD11Device11_left 264 19 0 1127483 40729140 = (1127483, 40729140) := by decide +kernel
private theorem upper2901ProjectionD11Device11_left : pluckerUGFast 111 32 32 11 143 11 = (1127483, 40729140) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device11_left root_upper2901ProjectionD11Device11_left cm_upper2901ProjectionD11Device11_left rl_upper2901ProjectionD11Device11_left
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device11_left_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device11_left_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device11_left_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device11_left_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device11_left_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device11_left_5]
  exact upper2901ProjectionD11Device11_left_6
theorem upper2901ProjectionD11Device11_ok : proved 2901 3100 upper2901ProjectionD11Device11 := by
  change skewCheck 2901 3100 8500000 11 ⟨81,111,32,32,11,10,161⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device11_count upper2901ProjectionD11Device11_rank upper2901ProjectionD11Device11_left upper2901ProjectionD11Device11_right (by decide +kernel)

def upper2901ProjectionD11Device12 : Device := ⟨⟨102,140,39,39,16,23,352⟩, 25000000, 16⟩
private theorem upper2901ProjectionD11Device12_count : triStatsFast 140 39 39 16 = (49572, 3938696, 1234744) := by decide +kernel
private theorem upper2901ProjectionD11Device12_rank_0 : triRankChunk 102 39 39 16 70 71 0 = 273595 := by decide +kernel
private theorem upper2901ProjectionD11Device12_rank_1 : triRankChunk 102 39 39 16 70 1 273595 = 1491206 := by decide +kernel
private theorem upper2901ProjectionD11Device12_rank_2 : triRankChunk 102 39 39 16 1 0 1491206 = 1491308 := by decide +kernel
private theorem upper2901ProjectionD11Device12_rank : triRankFastB 102 140 39 39 16 = 1491308 := by
  apply triRankFastB_of_chunk
  rw [show 140 + 1 = 70 + 71 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device12_rank_0]
  rw [show 71 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device12_rank_1]
  exact upper2901ProjectionD11Device12_rank_2
private def cML_upper2901ProjectionD11Device12_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_upper2901ProjectionD11Device12_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397]
private theorem cMF_upper2901ProjectionD11Device12_right : cFastB 39 39 16 179 39 39 = 408 := by decide +kernel
private theorem root_upper2901ProjectionD11Device12_right : Nat.sqrt 408 = 20 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device12_right : buildCMid 39 39 16 179 (nmin (140 + 1) 39) 0 = cML_upper2901ProjectionD11Device12_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device12_right : buildRInf 23 408 200 1 = rIL_upper2901ProjectionD11Device12_right := by decide +kernel
private theorem upper2901ProjectionD11Device12_right_0 : pluckerChunk 140 39 39 16 179 23 20 cML_upper2901ProjectionD11Device12_right rIL_upper2901ProjectionD11Device12_right 408 26 192 0 0 = (183050, 4730060) := by decide +kernel
private theorem upper2901ProjectionD11Device12_right_1 : pluckerChunk 140 39 39 16 179 23 20 cML_upper2901ProjectionD11Device12_right rIL_upper2901ProjectionD11Device12_right 408 26 166 183050 4730060 = (1012014, 30788233) := by decide +kernel
private theorem upper2901ProjectionD11Device12_right_2 : pluckerChunk 140 39 39 16 179 23 20 cML_upper2901ProjectionD11Device12_right rIL_upper2901ProjectionD11Device12_right 408 26 140 1012014 30788233 = (1728522, 69070269) := by decide +kernel
private theorem upper2901ProjectionD11Device12_right_3 : pluckerChunk 140 39 39 16 179 23 20 cML_upper2901ProjectionD11Device12_right rIL_upper2901ProjectionD11Device12_right 408 26 114 1728522 69070269 = (2169222, 103929041) := by decide +kernel
private theorem upper2901ProjectionD11Device12_right_4 : pluckerChunk 140 39 39 16 179 23 20 cML_upper2901ProjectionD11Device12_right rIL_upper2901ProjectionD11Device12_right 408 26 88 2169222 103929041 = (2335899, 121218547) := by decide +kernel
private theorem upper2901ProjectionD11Device12_right_5 : pluckerChunk 140 39 39 16 179 23 20 cML_upper2901ProjectionD11Device12_right rIL_upper2901ProjectionD11Device12_right 408 26 62 2335899 121218547 = (2341584, 121936171) := by decide +kernel
private theorem upper2901ProjectionD11Device12_right_6 : pluckerChunk 140 39 39 16 179 23 20 cML_upper2901ProjectionD11Device12_right rIL_upper2901ProjectionD11Device12_right 408 26 36 2341584 121936171 = (2341584, 121936171) := by decide +kernel
private theorem upper2901ProjectionD11Device12_right_7 : pluckerChunk 140 39 39 16 179 23 20 cML_upper2901ProjectionD11Device12_right rIL_upper2901ProjectionD11Device12_right 408 26 10 2341584 121936171 = (2341584, 121936171) := by decide +kernel
private theorem upper2901ProjectionD11Device12_right_8 : pluckerChunk 140 39 39 16 179 23 20 cML_upper2901ProjectionD11Device12_right rIL_upper2901ProjectionD11Device12_right 408 10 0 2341584 121936171 = (2341584, 121936171) := by decide +kernel
private theorem upper2901ProjectionD11Device12_right : pluckerUGFast 140 39 39 16 179 23 = (2341584, 121936171) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device12_right root_upper2901ProjectionD11Device12_right cm_upper2901ProjectionD11Device12_right rl_upper2901ProjectionD11Device12_right
  rw [show 39 + 179 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device12_right_0]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device12_right_1]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device12_right_2]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device12_right_3]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device12_right_4]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device12_right_5]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device12_right_6]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device12_right_7]
  exact upper2901ProjectionD11Device12_right_8
private def cML_upper2901ProjectionD11Device12_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_upper2901ProjectionD11Device12_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404]
private theorem cMF_upper2901ProjectionD11Device12_left : cFastB 39 39 16 179 39 39 = 408 := by decide +kernel
private theorem root_upper2901ProjectionD11Device12_left : Nat.sqrt 408 = 20 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device12_left : buildCMid 39 39 16 179 (nmin (140 + 1) 39) 0 = cML_upper2901ProjectionD11Device12_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device12_left : buildRInf 16 408 200 1 = rIL_upper2901ProjectionD11Device12_left := by decide +kernel
private theorem upper2901ProjectionD11Device12_left_0 : pluckerChunk 140 39 39 16 179 16 20 cML_upper2901ProjectionD11Device12_left rIL_upper2901ProjectionD11Device12_left 408 26 192 0 0 = (195153, 3676413) := by decide +kernel
private theorem upper2901ProjectionD11Device12_left_1 : pluckerChunk 140 39 39 16 179 16 20 cML_upper2901ProjectionD11Device12_left rIL_upper2901ProjectionD11Device12_left 408 26 166 195153 3676413 = (1088358, 25444365) := by decide +kernel
private theorem upper2901ProjectionD11Device12_left_2 : pluckerChunk 140 39 39 16 179 16 20 cML_upper2901ProjectionD11Device12_left rIL_upper2901ProjectionD11Device12_left 408 26 140 1088358 25444365 = (1880682, 62144717) := by decide +kernel
private theorem upper2901ProjectionD11Device12_left_3 : pluckerChunk 140 39 39 16 179 16 20 cML_upper2901ProjectionD11Device12_left rIL_upper2901ProjectionD11Device12_left 408 26 114 1880682 62144717 = (2397198, 99364237) := by decide +kernel
private theorem upper2901ProjectionD11Device12_left_4 : pluckerChunk 140 39 39 16 179 16 20 cML_upper2901ProjectionD11Device12_left rIL_upper2901ProjectionD11Device12_left 408 26 88 2397198 99364237 = (2637987, 122768694) := by decide +kernel
private theorem upper2901ProjectionD11Device12_left_5 : pluckerChunk 140 39 39 16 179 16 20 cML_upper2901ProjectionD11Device12_left rIL_upper2901ProjectionD11Device12_left 408 26 62 2637987 122768694 = (2663592, 125824325) := by decide +kernel
private theorem upper2901ProjectionD11Device12_left_6 : pluckerChunk 140 39 39 16 179 16 20 cML_upper2901ProjectionD11Device12_left rIL_upper2901ProjectionD11Device12_left 408 26 36 2663592 125824325 = (2663592, 125824325) := by decide +kernel
private theorem upper2901ProjectionD11Device12_left_7 : pluckerChunk 140 39 39 16 179 16 20 cML_upper2901ProjectionD11Device12_left rIL_upper2901ProjectionD11Device12_left 408 26 10 2663592 125824325 = (2663592, 125824325) := by decide +kernel
private theorem upper2901ProjectionD11Device12_left_8 : pluckerChunk 140 39 39 16 179 16 20 cML_upper2901ProjectionD11Device12_left rIL_upper2901ProjectionD11Device12_left 408 10 0 2663592 125824325 = (2663592, 125824325) := by decide +kernel
private theorem upper2901ProjectionD11Device12_left : pluckerUGFast 140 39 39 16 179 16 = (2663592, 125824325) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device12_left root_upper2901ProjectionD11Device12_left cm_upper2901ProjectionD11Device12_left rl_upper2901ProjectionD11Device12_left
  rw [show 39 + 179 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device12_left_0]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device12_left_1]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device12_left_2]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device12_left_3]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device12_left_4]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device12_left_5]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device12_left_6]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device12_left_7]
  exact upper2901ProjectionD11Device12_left_8
theorem upper2901ProjectionD11Device12_ok : proved 2901 3100 upper2901ProjectionD11Device12 := by
  change skewCheck 2901 3100 25000000 16 ⟨102,140,39,39,16,23,352⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device12_count upper2901ProjectionD11Device12_rank upper2901ProjectionD11Device12_left upper2901ProjectionD11Device12_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper2901ProjectionD11Device13 : Device := ⟨⟨112,153,46,46,17,15,142⟩, 8500000, 17⟩
private theorem upper2901ProjectionD11Device13_count : triStatsFast 153 46 46 17 = (70740, 6197625, 2046381) := by decide +kernel
private theorem upper2901ProjectionD11Device13_rank_0 : triRankChunk 112 46 46 17 70 84 0 = 347574 := by decide +kernel
private theorem upper2901ProjectionD11Device13_rank_1 : triRankChunk 112 46 46 17 70 14 347574 = 2263243 := by decide +kernel
private theorem upper2901ProjectionD11Device13_rank_2 : triRankChunk 112 46 46 17 14 0 2263243 = 2320503 := by decide +kernel
private theorem upper2901ProjectionD11Device13_rank : triRankFastB 112 153 46 46 17 = 2320503 := by
  apply triRankFastB_of_chunk
  rw [show 153 + 1 = 70 + 84 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device13_rank_0]
  rw [show 84 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device13_rank_1]
  exact upper2901ProjectionD11Device13_rank_2
private def cML_upper2901ProjectionD11Device13_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537, 539]
private def rIL_upper2901ProjectionD11Device13_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510]
private theorem cMF_upper2901ProjectionD11Device13_right : cFastB 46 46 17 199 46 46 = 540 := by decide +kernel
private theorem root_upper2901ProjectionD11Device13_right : Nat.sqrt 540 = 23 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device13_right : buildCMid 46 46 17 199 (nmin (153 + 1) 46) 0 = cML_upper2901ProjectionD11Device13_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device13_right : buildRInf 15 540 200 1 = rIL_upper2901ProjectionD11Device13_right := by decide +kernel
private theorem upper2901ProjectionD11Device13_right_0 : pluckerChunk 153 46 46 17 199 15 23 cML_upper2901ProjectionD11Device13_right rIL_upper2901ProjectionD11Device13_right 540 26 219 0 0 = (219359, 3912460) := by decide +kernel
private theorem upper2901ProjectionD11Device13_right_1 : pluckerChunk 153 46 46 17 199 15 23 cML_upper2901ProjectionD11Device13_right rIL_upper2901ProjectionD11Device13_right 540 26 193 219359 3912460 = (1382305, 28738109) := by decide +kernel
private theorem upper2901ProjectionD11Device13_right_2 : pluckerChunk 153 46 46 17 199 15 23 cML_upper2901ProjectionD11Device13_right rIL_upper2901ProjectionD11Device13_right 540 26 167 1382305 28738109 = (2666193, 79116075) := by decide +kernel
private theorem upper2901ProjectionD11Device13_right_3 : pluckerChunk 153 46 46 17 199 15 23 cML_upper2901ProjectionD11Device13_right rIL_upper2901ProjectionD11Device13_right 540 26 141 2666193 79116075 = (3585163, 138941165) := by decide +kernel
private theorem upper2901ProjectionD11Device13_right_4 : pluckerChunk 153 46 46 17 199 15 23 cML_upper2901ProjectionD11Device13_right rIL_upper2901ProjectionD11Device13_right 540 26 115 3585163 138941165 = (4139093, 189241415) := by decide +kernel
private theorem upper2901ProjectionD11Device13_right_5 : pluckerChunk 153 46 46 17 199 15 23 cML_upper2901ProjectionD11Device13_right rIL_upper2901ProjectionD11Device13_right 540 26 89 4139093 189241415 = (4334543, 211826364) := by decide +kernel
private theorem upper2901ProjectionD11Device13_right_6 : pluckerChunk 153 46 46 17 199 15 23 cML_upper2901ProjectionD11Device13_right rIL_upper2901ProjectionD11Device13_right 540 26 63 4334543 211826364 = (4340848, 212701846) := by decide +kernel
private theorem upper2901ProjectionD11Device13_right_7 : pluckerChunk 153 46 46 17 199 15 23 cML_upper2901ProjectionD11Device13_right rIL_upper2901ProjectionD11Device13_right 540 26 37 4340848 212701846 = (4340848, 212701846) := by decide +kernel
private theorem upper2901ProjectionD11Device13_right_8 : pluckerChunk 153 46 46 17 199 15 23 cML_upper2901ProjectionD11Device13_right rIL_upper2901ProjectionD11Device13_right 540 26 11 4340848 212701846 = (4340848, 212701846) := by decide +kernel
private theorem upper2901ProjectionD11Device13_right_9 : pluckerChunk 153 46 46 17 199 15 23 cML_upper2901ProjectionD11Device13_right rIL_upper2901ProjectionD11Device13_right 540 11 0 4340848 212701846 = (4340848, 212701846) := by decide +kernel
private theorem upper2901ProjectionD11Device13_right : pluckerUGFast 153 46 46 17 199 15 = (4340848, 212701846) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device13_right root_upper2901ProjectionD11Device13_right cm_upper2901ProjectionD11Device13_right rl_upper2901ProjectionD11Device13_right
  rw [show 46 + 199 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device13_right_0]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device13_right_1]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device13_right_2]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device13_right_3]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device13_right_4]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device13_right_5]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device13_right_6]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device13_right_7]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device13_right_8]
  exact upper2901ProjectionD11Device13_right_9
private def cML_upper2901ProjectionD11Device13_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537, 539]
private def rIL_upper2901ProjectionD11Device13_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem cMF_upper2901ProjectionD11Device13_left : cFastB 46 46 17 199 46 46 = 540 := by decide +kernel
private theorem root_upper2901ProjectionD11Device13_left : Nat.sqrt 540 = 23 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device13_left : buildCMid 46 46 17 199 (nmin (153 + 1) 46) 0 = cML_upper2901ProjectionD11Device13_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device13_left : buildRInf 17 540 200 1 = rIL_upper2901ProjectionD11Device13_left := by decide +kernel
private theorem upper2901ProjectionD11Device13_left_0 : pluckerChunk 153 46 46 17 199 17 23 cML_upper2901ProjectionD11Device13_left rIL_upper2901ProjectionD11Device13_left 540 26 219 0 0 = (215901, 4282662) := by decide +kernel
private theorem upper2901ProjectionD11Device13_left_1 : pluckerChunk 153 46 46 17 199 17 23 cML_upper2901ProjectionD11Device13_left rIL_upper2901ProjectionD11Device13_left 540 26 193 215901 4282662 = (1357930, 30979326) := by decide +kernel
private theorem upper2901ProjectionD11Device13_left_2 : pluckerChunk 153 46 46 17 199 17 23 cML_upper2901ProjectionD11Device13_left rIL_upper2901ProjectionD11Device13_left 540 26 167 1357930 30979326 = (2610085, 82951309) := by decide +kernel
private theorem upper2901ProjectionD11Device13_left_3 : pluckerChunk 153 46 46 17 199 17 23 cML_upper2901ProjectionD11Device13_left rIL_upper2901ProjectionD11Device13_left 540 26 141 2610085 82951309 = (3497231, 142723203) := by decide +kernel
private theorem upper2901ProjectionD11Device13_left_4 : pluckerChunk 153 46 46 17 199 17 23 cML_upper2901ProjectionD11Device13_left rIL_upper2901ProjectionD11Device13_left 540 26 115 3497231 142723203 = (4019337, 191315409) := by decide +kernel
private theorem upper2901ProjectionD11Device13_left_5 : pluckerChunk 153 46 46 17 199 17 23 cML_upper2901ProjectionD11Device13_left rIL_upper2901ProjectionD11Device13_left 540 26 89 4019337 191315409 = (4186402, 210971566) := by decide +kernel
private theorem upper2901ProjectionD11Device13_left_6 : pluckerChunk 153 46 46 17 199 17 23 cML_upper2901ProjectionD11Device13_left rIL_upper2901ProjectionD11Device13_left 540 26 63 4186402 210971566 = (4189212, 211369626) := by decide +kernel
private theorem upper2901ProjectionD11Device13_left_7 : pluckerChunk 153 46 46 17 199 17 23 cML_upper2901ProjectionD11Device13_left rIL_upper2901ProjectionD11Device13_left 540 26 37 4189212 211369626 = (4189212, 211369626) := by decide +kernel
private theorem upper2901ProjectionD11Device13_left_8 : pluckerChunk 153 46 46 17 199 17 23 cML_upper2901ProjectionD11Device13_left rIL_upper2901ProjectionD11Device13_left 540 26 11 4189212 211369626 = (4189212, 211369626) := by decide +kernel
private theorem upper2901ProjectionD11Device13_left_9 : pluckerChunk 153 46 46 17 199 17 23 cML_upper2901ProjectionD11Device13_left rIL_upper2901ProjectionD11Device13_left 540 11 0 4189212 211369626 = (4189212, 211369626) := by decide +kernel
private theorem upper2901ProjectionD11Device13_left : pluckerUGFast 153 46 46 17 199 17 = (4189212, 211369626) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device13_left root_upper2901ProjectionD11Device13_left cm_upper2901ProjectionD11Device13_left rl_upper2901ProjectionD11Device13_left
  rw [show 46 + 199 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device13_left_0]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device13_left_1]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device13_left_2]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device13_left_3]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device13_left_4]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device13_left_5]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device13_left_6]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device13_left_7]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device13_left_8]
  exact upper2901ProjectionD11Device13_left_9
theorem upper2901ProjectionD11Device13_ok : proved 2901 3100 upper2901ProjectionD11Device13 := by
  change skewCheck 2901 3100 8500000 17 ⟨112,153,46,46,17,15,142⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device13_count upper2901ProjectionD11Device13_rank upper2901ProjectionD11Device13_left upper2901ProjectionD11Device13_right (by decide +kernel)

def upper2901ProjectionD11Device14 : Device := ⟨⟨67,92,26,26,9,5,129⟩, 8500000, 9⟩
private theorem upper2901ProjectionD11Device14_count : triStatsFast 92 26 26 9 = (14400, 752835, 232470) := by decide +kernel
private theorem upper2901ProjectionD11Device14_rank_0 : triRankChunk 67 26 26 9 70 23 0 = 192570 := by decide +kernel
private theorem upper2901ProjectionD11Device14_rank_1 : triRankChunk 67 26 26 9 23 0 192570 = 285270 := by decide +kernel
private theorem upper2901ProjectionD11Device14_rank : triRankFastB 67 92 26 26 9 = 285270 := by
  apply triRankFastB_of_chunk
  rw [show 92 + 1 = 70 + 23 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device14_rank_0]
  exact upper2901ProjectionD11Device14_rank_1
private def cML_upper2901ProjectionD11Device14_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_upper2901ProjectionD11Device14_right : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165]
private theorem cMF_upper2901ProjectionD11Device14_right : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem root_upper2901ProjectionD11Device14_right : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device14_right : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_upper2901ProjectionD11Device14_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device14_right : buildRInf 5 180 200 1 = rIL_upper2901ProjectionD11Device14_right := by decide +kernel
private theorem upper2901ProjectionD11Device14_right_0 : pluckerChunk 92 26 26 9 118 5 13 cML_upper2901ProjectionD11Device14_right rIL_upper2901ProjectionD11Device14_right 180 26 118 0 0 = (128505, 1022555) := by decide +kernel
private theorem upper2901ProjectionD11Device14_right_1 : pluckerChunk 92 26 26 9 118 5 13 cML_upper2901ProjectionD11Device14_right rIL_upper2901ProjectionD11Device14_right 180 26 92 128505 1022555 = (406982, 6520026) := by decide +kernel
private theorem upper2901ProjectionD11Device14_right_2 : pluckerChunk 92 26 26 9 118 5 13 cML_upper2901ProjectionD11Device14_right rIL_upper2901ProjectionD11Device14_right 180 26 66 406982 6520026 = (564802, 13589296) := by decide +kernel
private theorem upper2901ProjectionD11Device14_right_3 : pluckerChunk 92 26 26 9 118 5 13 cML_upper2901ProjectionD11Device14_right rIL_upper2901ProjectionD11Device14_right 180 26 40 564802 13589296 = (605447, 16329466) := by decide +kernel
private theorem upper2901ProjectionD11Device14_right_4 : pluckerChunk 92 26 26 9 118 5 13 cML_upper2901ProjectionD11Device14_right rIL_upper2901ProjectionD11Device14_right 180 26 14 605447 16329466 = (605462, 16330816) := by decide +kernel
private theorem upper2901ProjectionD11Device14_right_5 : pluckerChunk 92 26 26 9 118 5 13 cML_upper2901ProjectionD11Device14_right rIL_upper2901ProjectionD11Device14_right 180 14 0 605462 16330816 = (605462, 16330816) := by decide +kernel
private theorem upper2901ProjectionD11Device14_right : pluckerUGFast 92 26 26 9 118 5 = (605462, 16330816) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device14_right root_upper2901ProjectionD11Device14_right cm_upper2901ProjectionD11Device14_right rl_upper2901ProjectionD11Device14_right
  rw [show 26 + 118 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device14_right_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device14_right_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device14_right_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device14_right_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device14_right_4]
  exact upper2901ProjectionD11Device14_right_5
private def cML_upper2901ProjectionD11Device14_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_upper2901ProjectionD11Device14_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171]
private theorem cMF_upper2901ProjectionD11Device14_left : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem root_upper2901ProjectionD11Device14_left : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device14_left : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_upper2901ProjectionD11Device14_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device14_left : buildRInf 9 180 200 1 = rIL_upper2901ProjectionD11Device14_left := by decide +kernel
private theorem upper2901ProjectionD11Device14_left_0 : pluckerChunk 92 26 26 9 118 9 13 cML_upper2901ProjectionD11Device14_left rIL_upper2901ProjectionD11Device14_left 180 26 118 0 0 = (121725, 1455755) := by decide +kernel
private theorem upper2901ProjectionD11Device14_left_1 : pluckerChunk 92 26 26 9 118 9 13 cML_upper2901ProjectionD11Device14_left rIL_upper2901ProjectionD11Device14_left 180 26 92 121725 1455755 = (376998, 7738980) := by decide +kernel
private theorem upper2901ProjectionD11Device14_left_2 : pluckerChunk 92 26 26 9 118 9 13 cML_upper2901ProjectionD11Device14_left rIL_upper2901ProjectionD11Device14_left 180 26 66 376998 7738980 = (510690, 14397918) := by decide +kernel
private theorem upper2901ProjectionD11Device14_left_3 : pluckerChunk 92 26 26 9 118 9 13 cML_upper2901ProjectionD11Device14_left rIL_upper2901ProjectionD11Device14_left 180 26 40 510690 14397918 = (533868, 16051702) := by decide +kernel
private theorem upper2901ProjectionD11Device14_left_4 : pluckerChunk 92 26 26 9 118 9 13 cML_upper2901ProjectionD11Device14_left rIL_upper2901ProjectionD11Device14_left 180 26 14 533868 16051702 = (533868, 16051702) := by decide +kernel
private theorem upper2901ProjectionD11Device14_left_5 : pluckerChunk 92 26 26 9 118 9 13 cML_upper2901ProjectionD11Device14_left rIL_upper2901ProjectionD11Device14_left 180 14 0 533868 16051702 = (533868, 16051702) := by decide +kernel
private theorem upper2901ProjectionD11Device14_left : pluckerUGFast 92 26 26 9 118 9 = (533868, 16051702) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device14_left root_upper2901ProjectionD11Device14_left cm_upper2901ProjectionD11Device14_left rl_upper2901ProjectionD11Device14_left
  rw [show 26 + 118 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device14_left_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device14_left_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device14_left_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device14_left_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device14_left_4]
  exact upper2901ProjectionD11Device14_left_5
theorem upper2901ProjectionD11Device14_ok : proved 2901 3100 upper2901ProjectionD11Device14 := by
  change skewCheck 2901 3100 8500000 9 ⟨67,92,26,26,9,5,129⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device14_count upper2901ProjectionD11Device14_rank upper2901ProjectionD11Device14_left upper2901ProjectionD11Device14_right (by decide +kernel)

def upper2901ProjectionD11Device15 : Device := ⟨⟨59,81,23,23,8,2,94⟩, 8500000, 8⟩
private theorem upper2901ProjectionD11Device15_count : triStatsFast 81 23 23 8 = (10152, 467520, 144876) := by decide +kernel
private theorem upper2901ProjectionD11Device15_rank_0 : triRankChunk 59 23 23 8 70 12 0 = 159312 := by decide +kernel
private theorem upper2901ProjectionD11Device15_rank_1 : triRankChunk 59 23 23 8 12 0 159312 = 177300 := by decide +kernel
private theorem upper2901ProjectionD11Device15_rank : triRankFastB 59 81 23 23 8 = 177300 := by
  apply triRankFastB_of_chunk
  rw [show 81 + 1 = 70 + 12 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device15_rank_0]
  exact upper2901ProjectionD11Device15_rank_1
private def cML_upper2901ProjectionD11Device15_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_upper2901ProjectionD11Device15_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135]
private theorem cMF_upper2901ProjectionD11Device15_right : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_upper2901ProjectionD11Device15_right : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device15_right : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_upper2901ProjectionD11Device15_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device15_right : buildRInf 2 144 200 1 = rIL_upper2901ProjectionD11Device15_right := by decide +kernel
private theorem upper2901ProjectionD11Device15_right_0 : pluckerChunk 81 23 23 8 104 2 12 cML_upper2901ProjectionD11Device15_right rIL_upper2901ProjectionD11Device15_right 144 26 101 0 0 = (110774, 566744) := by decide +kernel
private theorem upper2901ProjectionD11Device15_right_1 : pluckerChunk 81 23 23 8 104 2 12 cML_upper2901ProjectionD11Device15_right rIL_upper2901ProjectionD11Device15_right 144 26 75 110774 566744 = (305358, 3991662) := by decide +kernel
private theorem upper2901ProjectionD11Device15_right_2 : pluckerChunk 81 23 23 8 104 2 12 cML_upper2901ProjectionD11Device15_right rIL_upper2901ProjectionD11Device15_right 144 26 49 305358 3991662 = (403768, 8135906) := by decide +kernel
private theorem upper2901ProjectionD11Device15_right_3 : pluckerChunk 81 23 23 8 104 2 12 cML_upper2901ProjectionD11Device15_right rIL_upper2901ProjectionD11Device15_right 144 26 23 403768 8135906 = (418313, 9050662) := by decide +kernel
private theorem upper2901ProjectionD11Device15_right_4 : pluckerChunk 81 23 23 8 104 2 12 cML_upper2901ProjectionD11Device15_right rIL_upper2901ProjectionD11Device15_right 144 23 0 418313 9050662 = (418313, 9050662) := by decide +kernel
private theorem upper2901ProjectionD11Device15_right : pluckerUGFast 81 23 23 8 104 2 = (418313, 9050662) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device15_right root_upper2901ProjectionD11Device15_right cm_upper2901ProjectionD11Device15_right rl_upper2901ProjectionD11Device15_right
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device15_right_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device15_right_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device15_right_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device15_right_3]
  exact upper2901ProjectionD11Device15_right_4
private def cML_upper2901ProjectionD11Device15_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_upper2901ProjectionD11Device15_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132]
private theorem cMF_upper2901ProjectionD11Device15_left : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_upper2901ProjectionD11Device15_left : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device15_left : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_upper2901ProjectionD11Device15_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device15_left : buildRInf 8 144 200 1 = rIL_upper2901ProjectionD11Device15_left := by decide +kernel
private theorem upper2901ProjectionD11Device15_left_0 : pluckerChunk 81 23 23 8 104 8 12 cML_upper2901ProjectionD11Device15_left rIL_upper2901ProjectionD11Device15_left 144 26 101 0 0 = (100814, 1130521) := by decide +kernel
private theorem upper2901ProjectionD11Device15_left_1 : pluckerChunk 81 23 23 8 104 8 12 cML_upper2901ProjectionD11Device15_left rIL_upper2901ProjectionD11Device15_left 144 26 75 100814 1130521 = (263465, 5349560) := by decide +kernel
private theorem upper2901ProjectionD11Device15_left_2 : pluckerChunk 81 23 23 8 104 8 12 cML_upper2901ProjectionD11Device15_left rIL_upper2901ProjectionD11Device15_left 144 26 49 263465 5349560 = (328816, 8635110) := by decide +kernel
private theorem upper2901ProjectionD11Device15_left_3 : pluckerChunk 81 23 23 8 104 8 12 cML_upper2901ProjectionD11Device15_left rIL_upper2901ProjectionD11Device15_left 144 26 23 328816 8635110 = (331071, 8794292) := by decide +kernel
private theorem upper2901ProjectionD11Device15_left_4 : pluckerChunk 81 23 23 8 104 8 12 cML_upper2901ProjectionD11Device15_left rIL_upper2901ProjectionD11Device15_left 144 23 0 331071 8794292 = (331071, 8794292) := by decide +kernel
private theorem upper2901ProjectionD11Device15_left : pluckerUGFast 81 23 23 8 104 8 = (331071, 8794292) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device15_left root_upper2901ProjectionD11Device15_left cm_upper2901ProjectionD11Device15_left rl_upper2901ProjectionD11Device15_left
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device15_left_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device15_left_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device15_left_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device15_left_3]
  exact upper2901ProjectionD11Device15_left_4
theorem upper2901ProjectionD11Device15_ok : proved 2901 3100 upper2901ProjectionD11Device15 := by
  change skewCheck 2901 3100 8500000 8 ⟨59,81,23,23,8,2,94⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device15_count upper2901ProjectionD11Device15_rank upper2901ProjectionD11Device15_left upper2901ProjectionD11Device15_right (by decide +kernel)

def upper2901ProjectionD11Device16 : Device := ⟨⟨54,74,21,21,7,2,117⟩, 8500000, 7⟩
private theorem upper2901ProjectionD11Device16_count : triStatsFast 74 21 21 7 = (7740, 325580, 100072) := by decide +kernel
private theorem upper2901ProjectionD11Device16_rank_0 : triRankChunk 54 21 21 7 70 5 0 = 122459 := by decide +kernel
private theorem upper2901ProjectionD11Device16_rank_1 : triRankChunk 54 21 21 7 5 0 122459 = 124244 := by decide +kernel
private theorem upper2901ProjectionD11Device16_rank : triRankFastB 54 74 21 21 7 = 124244 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device16_rank_0]
  exact upper2901ProjectionD11Device16_rank_1
private def cML_upper2901ProjectionD11Device16_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_upper2901ProjectionD11Device16_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112]
private theorem cMF_upper2901ProjectionD11Device16_right : cFastB 21 21 7 95 21 21 = 120 := by decide +kernel
private theorem root_upper2901ProjectionD11Device16_right : Nat.sqrt 120 = 10 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device16_right : buildCMid 21 21 7 95 (nmin (74 + 1) 21) 0 = cML_upper2901ProjectionD11Device16_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device16_right : buildRInf 2 120 200 1 = rIL_upper2901ProjectionD11Device16_right := by decide +kernel
private theorem upper2901ProjectionD11Device16_right_0 : pluckerChunk 74 21 21 7 95 2 10 cML_upper2901ProjectionD11Device16_right rIL_upper2901ProjectionD11Device16_right 120 26 90 0 0 = (92922, 503157) := by decide +kernel
private theorem upper2901ProjectionD11Device16_right_1 : pluckerChunk 74 21 21 7 95 2 10 cML_upper2901ProjectionD11Device16_right rIL_upper2901ProjectionD11Device16_right 120 26 64 92922 503157 = (229822, 3164437) := by decide +kernel
private theorem upper2901ProjectionD11Device16_right_2 : pluckerChunk 74 21 21 7 95 2 10 cML_upper2901ProjectionD11Device16_right rIL_upper2901ProjectionD11Device16_right 120 26 38 229822 3164437 = (286032, 5608890) := by decide +kernel
private theorem upper2901ProjectionD11Device16_right_3 : pluckerChunk 74 21 21 7 95 2 10 cML_upper2901ProjectionD11Device16_right rIL_upper2901ProjectionD11Device16_right 120 26 12 286032 5608890 = (288685, 5776340) := by decide +kernel
private theorem upper2901ProjectionD11Device16_right_4 : pluckerChunk 74 21 21 7 95 2 10 cML_upper2901ProjectionD11Device16_right rIL_upper2901ProjectionD11Device16_right 120 12 0 288685 5776340 = (288685, 5776340) := by decide +kernel
private theorem upper2901ProjectionD11Device16_right : pluckerUGFast 74 21 21 7 95 2 = (288685, 5776340) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device16_right root_upper2901ProjectionD11Device16_right cm_upper2901ProjectionD11Device16_right rl_upper2901ProjectionD11Device16_right
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device16_right_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device16_right_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device16_right_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device16_right_3]
  exact upper2901ProjectionD11Device16_right_4
private def cML_upper2901ProjectionD11Device16_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_upper2901ProjectionD11Device16_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112]
private theorem cMF_upper2901ProjectionD11Device16_left : cFastB 21 21 7 95 21 21 = 120 := by decide +kernel
private theorem root_upper2901ProjectionD11Device16_left : Nat.sqrt 120 = 10 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device16_left : buildCMid 21 21 7 95 (nmin (74 + 1) 21) 0 = cML_upper2901ProjectionD11Device16_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device16_left : buildRInf 7 120 200 1 = rIL_upper2901ProjectionD11Device16_left := by decide +kernel
private theorem upper2901ProjectionD11Device16_left_0 : pluckerChunk 74 21 21 7 95 7 10 cML_upper2901ProjectionD11Device16_left rIL_upper2901ProjectionD11Device16_left 120 26 90 0 0 = (84924, 903480) := by decide +kernel
private theorem upper2901ProjectionD11Device16_left_1 : pluckerChunk 74 21 21 7 95 7 10 cML_upper2901ProjectionD11Device16_left rIL_upper2901ProjectionD11Device16_left 120 26 64 84924 903480 = (199298, 3932818) := by decide +kernel
private theorem upper2901ProjectionD11Device16_left_2 : pluckerChunk 74 21 21 7 95 7 10 cML_upper2901ProjectionD11Device16_left rIL_upper2901ProjectionD11Device16_left 120 26 38 199298 3932818 = (233462, 5624680) := by decide +kernel
private theorem upper2901ProjectionD11Device16_left_3 : pluckerChunk 74 21 21 7 95 7 10 cML_upper2901ProjectionD11Device16_left rIL_upper2901ProjectionD11Device16_left 120 26 12 233462 5624680 = (233500, 5627388) := by decide +kernel
private theorem upper2901ProjectionD11Device16_left_4 : pluckerChunk 74 21 21 7 95 7 10 cML_upper2901ProjectionD11Device16_left rIL_upper2901ProjectionD11Device16_left 120 12 0 233500 5627388 = (233500, 5627388) := by decide +kernel
private theorem upper2901ProjectionD11Device16_left : pluckerUGFast 74 21 21 7 95 7 = (233500, 5627388) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device16_left root_upper2901ProjectionD11Device16_left cm_upper2901ProjectionD11Device16_left rl_upper2901ProjectionD11Device16_left
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device16_left_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device16_left_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device16_left_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device16_left_3]
  exact upper2901ProjectionD11Device16_left_4
theorem upper2901ProjectionD11Device16_ok : proved 2901 3100 upper2901ProjectionD11Device16 := by
  change skewCheck 2901 3100 8500000 7 ⟨54,74,21,21,7,2,117⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device16_count upper2901ProjectionD11Device16_rank upper2901ProjectionD11Device16_left upper2901ProjectionD11Device16_right (by decide +kernel)

def upper2901ProjectionD11Device17 : Device := ⟨⟨54,74,20,20,6,2,147⟩, 8500000, 6⟩
private theorem upper2901ProjectionD11Device17_count : triStatsFast 74 20 20 6 = (6825, 285460, 82705) := by decide +kernel
private theorem upper2901ProjectionD11Device17_rank_0 : triRankChunk 54 20 20 6 70 5 0 = 108759 := by decide +kernel
private theorem upper2901ProjectionD11Device17_rank_1 : triRankChunk 54 20 20 6 5 0 108759 = 110544 := by decide +kernel
private theorem upper2901ProjectionD11Device17_rank : triRankFastB 54 74 20 20 6 = 110544 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device17_rank_0]
  exact upper2901ProjectionD11Device17_rank_1
private def cML_upper2901ProjectionD11Device17_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 90, 95, 99, 102, 104]
private def rIL_upper2901ProjectionD11Device17_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem cMF_upper2901ProjectionD11Device17_right : cFastB 20 20 6 94 20 20 = 105 := by decide +kernel
private theorem root_upper2901ProjectionD11Device17_right : Nat.sqrt 105 = 10 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device17_right : buildCMid 20 20 6 94 (nmin (74 + 1) 20) 0 = cML_upper2901ProjectionD11Device17_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device17_right : buildRInf 2 105 200 1 = rIL_upper2901ProjectionD11Device17_right := by decide +kernel
private theorem upper2901ProjectionD11Device17_right_0 : pluckerChunk 74 20 20 6 94 2 10 cML_upper2901ProjectionD11Device17_right rIL_upper2901ProjectionD11Device17_right 105 26 88 0 0 = (86622, 493742) := by decide +kernel
private theorem upper2901ProjectionD11Device17_right_1 : pluckerChunk 74 20 20 6 94 2 10 cML_upper2901ProjectionD11Device17_right rIL_upper2901ProjectionD11Device17_right 105 26 62 86622 493742 = (204221, 2928442) := by decide +kernel
private theorem upper2901ProjectionD11Device17_right_2 : pluckerChunk 74 20 20 6 94 2 10 cML_upper2901ProjectionD11Device17_right rIL_upper2901ProjectionD11Device17_right 105 26 36 204221 2928442 = (251058, 5024236) := by decide +kernel
private theorem upper2901ProjectionD11Device17_right_3 : pluckerChunk 74 20 20 6 94 2 10 cML_upper2901ProjectionD11Device17_right rIL_upper2901ProjectionD11Device17_right 105 26 10 251058 5024236 = (252798, 5136225) := by decide +kernel
private theorem upper2901ProjectionD11Device17_right_4 : pluckerChunk 74 20 20 6 94 2 10 cML_upper2901ProjectionD11Device17_right rIL_upper2901ProjectionD11Device17_right 105 10 0 252798 5136225 = (252798, 5136225) := by decide +kernel
private theorem upper2901ProjectionD11Device17_right : pluckerUGFast 74 20 20 6 94 2 = (252798, 5136225) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device17_right root_upper2901ProjectionD11Device17_right cm_upper2901ProjectionD11Device17_right rl_upper2901ProjectionD11Device17_right
  rw [show 20 + 94 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device17_right_0]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device17_right_1]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device17_right_2]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device17_right_3]
  exact upper2901ProjectionD11Device17_right_4
private def cML_upper2901ProjectionD11Device17_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 90, 95, 99, 102, 104]
private def rIL_upper2901ProjectionD11Device17_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem cMF_upper2901ProjectionD11Device17_left : cFastB 20 20 6 94 20 20 = 105 := by decide +kernel
private theorem root_upper2901ProjectionD11Device17_left : Nat.sqrt 105 = 10 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device17_left : buildCMid 20 20 6 94 (nmin (74 + 1) 20) 0 = cML_upper2901ProjectionD11Device17_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device17_left : buildRInf 6 105 200 1 = rIL_upper2901ProjectionD11Device17_left := by decide +kernel
private theorem upper2901ProjectionD11Device17_left_0 : pluckerChunk 74 20 20 6 94 6 10 cML_upper2901ProjectionD11Device17_left rIL_upper2901ProjectionD11Device17_left 105 26 88 0 0 = (80519, 802212) := by decide +kernel
private theorem upper2901ProjectionD11Device17_left_1 : pluckerChunk 74 20 20 6 94 6 10 cML_upper2901ProjectionD11Device17_left rIL_upper2901ProjectionD11Device17_left 105 26 62 80519 802212 = (182010, 3489988) := by decide +kernel
private theorem upper2901ProjectionD11Device17_left_2 : pluckerChunk 74 20 20 6 94 6 10 cML_upper2901ProjectionD11Device17_left rIL_upper2901ProjectionD11Device17_left 105 26 36 182010 3489988 = (213141, 5034548) := by decide +kernel
private theorem upper2901ProjectionD11Device17_left_3 : pluckerChunk 74 20 20 6 94 6 10 cML_upper2901ProjectionD11Device17_left rIL_upper2901ProjectionD11Device17_left 105 26 10 213141 5034548 = (213189, 5037957) := by decide +kernel
private theorem upper2901ProjectionD11Device17_left_4 : pluckerChunk 74 20 20 6 94 6 10 cML_upper2901ProjectionD11Device17_left rIL_upper2901ProjectionD11Device17_left 105 10 0 213189 5037957 = (213189, 5037957) := by decide +kernel
private theorem upper2901ProjectionD11Device17_left : pluckerUGFast 74 20 20 6 94 6 = (213189, 5037957) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device17_left root_upper2901ProjectionD11Device17_left cm_upper2901ProjectionD11Device17_left rl_upper2901ProjectionD11Device17_left
  rw [show 20 + 94 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device17_left_0]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device17_left_1]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device17_left_2]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device17_left_3]
  exact upper2901ProjectionD11Device17_left_4
theorem upper2901ProjectionD11Device17_ok : proved 2901 3100 upper2901ProjectionD11Device17 := by
  change skewCheck 2901 3100 8500000 6 ⟨54,74,20,20,6,2,147⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device17_count upper2901ProjectionD11Device17_rank upper2901ProjectionD11Device17_left upper2901ProjectionD11Device17_right (by decide +kernel)

def upper2901ProjectionD11Device18 : Device := ⟨⟨53,73,20,20,6,1,106⟩, 8500000, 6⟩
private theorem upper2901ProjectionD11Device18_count : triStatsFast 73 20 20 6 = (6720, 277690, 81396) := by decide +kernel
private theorem upper2901ProjectionD11Device18_rank_0 : triRankChunk 53 20 20 6 70 4 0 = 104909 := by decide +kernel
private theorem upper2901ProjectionD11Device18_rank_1 : triRankChunk 53 20 20 6 4 0 104909 = 105924 := by decide +kernel
private theorem upper2901ProjectionD11Device18_rank : triRankFastB 53 73 20 20 6 = 105924 := by
  apply triRankFastB_of_chunk
  rw [show 73 + 1 = 70 + 4 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device18_rank_0]
  exact upper2901ProjectionD11Device18_rank_1
private def cML_upper2901ProjectionD11Device18_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 90, 95, 99, 102, 104]
private def rIL_upper2901ProjectionD11Device18_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem cMF_upper2901ProjectionD11Device18_right : cFastB 20 20 6 93 20 20 = 105 := by decide +kernel
private theorem root_upper2901ProjectionD11Device18_right : Nat.sqrt 105 = 10 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device18_right : buildCMid 20 20 6 93 (nmin (73 + 1) 20) 0 = cML_upper2901ProjectionD11Device18_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device18_right : buildRInf 1 105 200 1 = rIL_upper2901ProjectionD11Device18_right := by decide +kernel
private theorem upper2901ProjectionD11Device18_right_0 : pluckerChunk 73 20 20 6 93 1 10 cML_upper2901ProjectionD11Device18_right rIL_upper2901ProjectionD11Device18_right 105 26 87 0 0 = (86808, 397545) := by decide +kernel
private theorem upper2901ProjectionD11Device18_right_1 : pluckerChunk 73 20 20 6 93 1 10 cML_upper2901ProjectionD11Device18_right rIL_upper2901ProjectionD11Device18_right 105 26 61 86808 397545 = (207135, 2652484) := by decide +kernel
private theorem upper2901ProjectionD11Device18_right_2 : pluckerChunk 73 20 20 6 93 1 10 cML_upper2901ProjectionD11Device18_right rIL_upper2901ProjectionD11Device18_right 105 26 35 207135 2652484 = (256900, 4781055) := by decide +kernel
private theorem upper2901ProjectionD11Device18_right_3 : pluckerChunk 73 20 20 6 93 1 10 cML_upper2901ProjectionD11Device18_right rIL_upper2901ProjectionD11Device18_right 105 26 9 256900 4781055 = (259333, 4932661) := by decide +kernel
private theorem upper2901ProjectionD11Device18_right_4 : pluckerChunk 73 20 20 6 93 1 10 cML_upper2901ProjectionD11Device18_right rIL_upper2901ProjectionD11Device18_right 105 9 0 259333 4932661 = (259333, 4932661) := by decide +kernel
private theorem upper2901ProjectionD11Device18_right : pluckerUGFast 73 20 20 6 93 1 = (259333, 4932661) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device18_right root_upper2901ProjectionD11Device18_right cm_upper2901ProjectionD11Device18_right rl_upper2901ProjectionD11Device18_right
  rw [show 20 + 93 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device18_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device18_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device18_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device18_right_3]
  exact upper2901ProjectionD11Device18_right_4
private def cML_upper2901ProjectionD11Device18_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 90, 95, 99, 102, 104]
private def rIL_upper2901ProjectionD11Device18_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem cMF_upper2901ProjectionD11Device18_left : cFastB 20 20 6 93 20 20 = 105 := by decide +kernel
private theorem root_upper2901ProjectionD11Device18_left : Nat.sqrt 105 = 10 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device18_left : buildCMid 20 20 6 93 (nmin (73 + 1) 20) 0 = cML_upper2901ProjectionD11Device18_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device18_left : buildRInf 6 105 200 1 = rIL_upper2901ProjectionD11Device18_left := by decide +kernel
private theorem upper2901ProjectionD11Device18_left_0 : pluckerChunk 73 20 20 6 93 6 10 cML_upper2901ProjectionD11Device18_left rIL_upper2901ProjectionD11Device18_left 105 26 87 0 0 = (79098, 787986) := by decide +kernel
private theorem upper2901ProjectionD11Device18_left_1 : pluckerChunk 73 20 20 6 93 6 10 cML_upper2901ProjectionD11Device18_left rIL_upper2901ProjectionD11Device18_left 105 26 61 79098 787986 = (177859, 3399803) := by decide +kernel
private theorem upper2901ProjectionD11Device18_left_2 : pluckerChunk 73 20 20 6 93 6 10 cML_upper2901ProjectionD11Device18_left rIL_upper2901ProjectionD11Device18_left 105 26 35 177859 3399803 = (206540, 4814821) := by decide +kernel
private theorem upper2901ProjectionD11Device18_left_3 : pluckerChunk 73 20 20 6 93 6 10 cML_upper2901ProjectionD11Device18_left rIL_upper2901ProjectionD11Device18_left 105 26 9 206540 4814821 = (206552, 4815676) := by decide +kernel
private theorem upper2901ProjectionD11Device18_left_4 : pluckerChunk 73 20 20 6 93 6 10 cML_upper2901ProjectionD11Device18_left rIL_upper2901ProjectionD11Device18_left 105 9 0 206552 4815676 = (206552, 4815676) := by decide +kernel
private theorem upper2901ProjectionD11Device18_left : pluckerUGFast 73 20 20 6 93 6 = (206552, 4815676) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device18_left root_upper2901ProjectionD11Device18_left cm_upper2901ProjectionD11Device18_left rl_upper2901ProjectionD11Device18_left
  rw [show 20 + 93 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device18_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device18_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device18_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device18_left_3]
  exact upper2901ProjectionD11Device18_left_4
theorem upper2901ProjectionD11Device18_ok : proved 2901 3100 upper2901ProjectionD11Device18 := by
  change skewCheck 2901 3100 8500000 6 ⟨53,73,20,20,6,1,106⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device18_count upper2901ProjectionD11Device18_rank upper2901ProjectionD11Device18_left upper2901ProjectionD11Device18_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper2901ProjectionD11Device19 : Device := ⟨⟨99,136,38,38,15,23,386⟩, 25000000, 15⟩
private theorem upper2901ProjectionD11Device19_count : triStatsFast 136 38 38 15 = (45312, 3498400, 1093968) := by decide +kernel
private theorem upper2901ProjectionD11Device19_rank_0 : triRankChunk 99 38 38 15 70 67 0 = 266713 := by decide +kernel
private theorem upper2901ProjectionD11Device19_rank_1 : triRankChunk 99 38 38 15 67 0 266713 = 1321440 := by decide +kernel
private theorem upper2901ProjectionD11Device19_rank : triRankFastB 99 136 38 38 15 = 1321440 := by
  apply triRankFastB_of_chunk
  rw [show 136 + 1 = 70 + 67 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device19_rank_0]
  exact upper2901ProjectionD11Device19_rank_1
private def cML_upper2901ProjectionD11Device19_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_upper2901ProjectionD11Device19_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363]
private theorem cMF_upper2901ProjectionD11Device19_right : cFastB 38 38 15 174 38 38 = 384 := by decide +kernel
private theorem root_upper2901ProjectionD11Device19_right : Nat.sqrt 384 = 19 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device19_right : buildCMid 38 38 15 174 (nmin (136 + 1) 38) 0 = cML_upper2901ProjectionD11Device19_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device19_right : buildRInf 23 384 200 1 = rIL_upper2901ProjectionD11Device19_right := by decide +kernel
private theorem upper2901ProjectionD11Device19_right_0 : pluckerChunk 136 38 38 15 174 23 19 cML_upper2901ProjectionD11Device19_right rIL_upper2901ProjectionD11Device19_right 384 26 186 0 0 = (176134, 4551532) := by decide +kernel
private theorem upper2901ProjectionD11Device19_right_1 : pluckerChunk 136 38 38 15 174 23 19 cML_upper2901ProjectionD11Device19_right rIL_upper2901ProjectionD11Device19_right 384 26 160 176134 4551532 = (937686, 28833976) := by decide +kernel
private theorem upper2901ProjectionD11Device19_right_2 : pluckerChunk 136 38 38 15 174 23 19 cML_upper2901ProjectionD11Device19_right rIL_upper2901ProjectionD11Device19_right 384 26 134 937686 28833976 = (1567484, 63061572) := by decide +kernel
private theorem upper2901ProjectionD11Device19_right_3 : pluckerChunk 136 38 38 15 174 23 19 cML_upper2901ProjectionD11Device19_right rIL_upper2901ProjectionD11Device19_right 384 26 108 1567484 63061572 = (1937698, 92658568) := by decide +kernel
private theorem upper2901ProjectionD11Device19_right_4 : pluckerChunk 136 38 38 15 174 23 19 cML_upper2901ProjectionD11Device19_right rIL_upper2901ProjectionD11Device19_right 384 26 82 1937698 92658568 = (2053548, 104707426) := by decide +kernel
private theorem upper2901ProjectionD11Device19_right_5 : pluckerChunk 136 38 38 15 174 23 19 cML_upper2901ProjectionD11Device19_right rIL_upper2901ProjectionD11Device19_right 384 26 56 2053548 104707426 = (2054484, 104826954) := by decide +kernel
private theorem upper2901ProjectionD11Device19_right_6 : pluckerChunk 136 38 38 15 174 23 19 cML_upper2901ProjectionD11Device19_right rIL_upper2901ProjectionD11Device19_right 384 26 30 2054484 104826954 = (2054484, 104826954) := by decide +kernel
private theorem upper2901ProjectionD11Device19_right_7 : pluckerChunk 136 38 38 15 174 23 19 cML_upper2901ProjectionD11Device19_right rIL_upper2901ProjectionD11Device19_right 384 26 4 2054484 104826954 = (2054484, 104826954) := by decide +kernel
private theorem upper2901ProjectionD11Device19_right_8 : pluckerChunk 136 38 38 15 174 23 19 cML_upper2901ProjectionD11Device19_right rIL_upper2901ProjectionD11Device19_right 384 4 0 2054484 104826954 = (2054484, 104826954) := by decide +kernel
private theorem upper2901ProjectionD11Device19_right : pluckerUGFast 136 38 38 15 174 23 = (2054484, 104826954) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device19_right root_upper2901ProjectionD11Device19_right cm_upper2901ProjectionD11Device19_right rl_upper2901ProjectionD11Device19_right
  rw [show 38 + 174 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device19_right_0]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device19_right_1]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device19_right_2]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device19_right_3]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device19_right_4]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device19_right_5]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device19_right_6]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device19_right_7]
  exact upper2901ProjectionD11Device19_right_8
private def cML_upper2901ProjectionD11Device19_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_upper2901ProjectionD11Device19_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369]
private theorem cMF_upper2901ProjectionD11Device19_left : cFastB 38 38 15 174 38 38 = 384 := by decide +kernel
private theorem root_upper2901ProjectionD11Device19_left : Nat.sqrt 384 = 19 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device19_left : buildCMid 38 38 15 174 (nmin (136 + 1) 38) 0 = cML_upper2901ProjectionD11Device19_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device19_left : buildRInf 15 384 200 1 = rIL_upper2901ProjectionD11Device19_left := by decide +kernel
private theorem upper2901ProjectionD11Device19_left_0 : pluckerChunk 136 38 38 15 174 15 19 cML_upper2901ProjectionD11Device19_left rIL_upper2901ProjectionD11Device19_left 384 26 186 0 0 = (189966, 3388860) := by decide +kernel
private theorem upper2901ProjectionD11Device19_left_1 : pluckerChunk 136 38 38 15 174 15 19 cML_upper2901ProjectionD11Device19_left rIL_upper2901ProjectionD11Device19_left 384 26 160 189966 3388860 = (1022295, 23202115) := by decide +kernel
private theorem upper2901ProjectionD11Device19_left_2 : pluckerChunk 136 38 38 15 174 15 19 cML_upper2901ProjectionD11Device19_left rIL_upper2901ProjectionD11Device19_left 384 26 134 1022295 23202115 = (1733811, 56083067) := by decide +kernel
private theorem upper2901ProjectionD11Device19_left_3 : pluckerChunk 136 38 38 15 174 15 19 cML_upper2901ProjectionD11Device19_left rIL_upper2901ProjectionD11Device19_left 384 26 108 1733811 56083067 = (2185743, 88582755) := by decide +kernel
private theorem upper2901ProjectionD11Device19_left_4 : pluckerChunk 136 38 38 15 174 15 19 cML_upper2901ProjectionD11Device19_left rIL_upper2901ProjectionD11Device19_left 384 26 82 2185743 88582755 = (2378501, 107244356) := by decide +kernel
private theorem upper2901ProjectionD11Device19_left_5 : pluckerChunk 136 38 38 15 174 15 19 cML_upper2901ProjectionD11Device19_left rIL_upper2901ProjectionD11Device19_left 384 26 56 2378501 107244356 = (2391507, 108789778) := by decide +kernel
private theorem upper2901ProjectionD11Device19_left_6 : pluckerChunk 136 38 38 15 174 15 19 cML_upper2901ProjectionD11Device19_left rIL_upper2901ProjectionD11Device19_left 384 26 30 2391507 108789778 = (2391507, 108789778) := by decide +kernel
private theorem upper2901ProjectionD11Device19_left_7 : pluckerChunk 136 38 38 15 174 15 19 cML_upper2901ProjectionD11Device19_left rIL_upper2901ProjectionD11Device19_left 384 26 4 2391507 108789778 = (2391507, 108789778) := by decide +kernel
private theorem upper2901ProjectionD11Device19_left_8 : pluckerChunk 136 38 38 15 174 15 19 cML_upper2901ProjectionD11Device19_left rIL_upper2901ProjectionD11Device19_left 384 4 0 2391507 108789778 = (2391507, 108789778) := by decide +kernel
private theorem upper2901ProjectionD11Device19_left : pluckerUGFast 136 38 38 15 174 15 = (2391507, 108789778) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device19_left root_upper2901ProjectionD11Device19_left cm_upper2901ProjectionD11Device19_left rl_upper2901ProjectionD11Device19_left
  rw [show 38 + 174 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device19_left_0]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device19_left_1]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device19_left_2]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device19_left_3]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device19_left_4]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device19_left_5]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device19_left_6]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device19_left_7]
  exact upper2901ProjectionD11Device19_left_8
theorem upper2901ProjectionD11Device19_ok : proved 2901 3100 upper2901ProjectionD11Device19 := by
  change skewCheck 2901 3100 25000000 15 ⟨99,136,38,38,15,23,386⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device19_count upper2901ProjectionD11Device19_rank upper2901ProjectionD11Device19_left upper2901ProjectionD11Device19_right (by decide +kernel)

def upper2901ProjectionD11Device20 : Device := ⟨⟨74,101,30,30,10,5,107⟩, 8500000, 10⟩
private theorem upper2901ProjectionD11Device20_count : triStatsFast 101 30 30 10 = (20097, 1160236, 372020) := by decide +kernel
private theorem upper2901ProjectionD11Device20_rank_0 : triRankChunk 74 30 30 10 70 32 0 = 233559 := by decide +kernel
private theorem upper2901ProjectionD11Device20_rank_1 : triRankChunk 74 30 30 10 32 0 233559 = 439226 := by decide +kernel
private theorem upper2901ProjectionD11Device20_rank : triRankFastB 74 101 30 30 10 = 439226 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device20_rank_0]
  exact upper2901ProjectionD11Device20_rank_1
private def cML_upper2901ProjectionD11Device20_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 176, 186, 195, 203, 210, 216, 221, 225, 228, 230]
private def rIL_upper2901ProjectionD11Device20_right : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem cMF_upper2901ProjectionD11Device20_right : cFastB 30 30 10 131 30 30 = 231 := by decide +kernel
private theorem root_upper2901ProjectionD11Device20_right : Nat.sqrt 231 = 15 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device20_right : buildCMid 30 30 10 131 (nmin (101 + 1) 30) 0 = cML_upper2901ProjectionD11Device20_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device20_right : buildRInf 5 231 200 1 = rIL_upper2901ProjectionD11Device20_right := by decide +kernel
private theorem upper2901ProjectionD11Device20_right_0 : pluckerChunk 101 30 30 10 131 5 15 cML_upper2901ProjectionD11Device20_right rIL_upper2901ProjectionD11Device20_right 231 26 135 0 0 = (145599, 1148809) := by decide +kernel
private theorem upper2901ProjectionD11Device20_right_1 : pluckerChunk 101 30 30 10 131 5 15 cML_upper2901ProjectionD11Device20_right rIL_upper2901ProjectionD11Device20_right 231 26 109 145599 1148809 = (556675, 8134402) := by decide +kernel
private theorem upper2901ProjectionD11Device20_right_2 : pluckerChunk 101 30 30 10 131 5 15 cML_upper2901ProjectionD11Device20_right rIL_upper2901ProjectionD11Device20_right 231 26 83 556675 8134402 = (825138, 19197506) := by decide +kernel
private theorem upper2901ProjectionD11Device20_right_3 : pluckerChunk 101 30 30 10 131 5 15 cML_upper2901ProjectionD11Device20_right rIL_upper2901ProjectionD11Device20_right 231 26 57 825138 19197506 = (937700, 26594902) := by decide +kernel
private theorem upper2901ProjectionD11Device20_right_4 : pluckerChunk 101 30 30 10 131 5 15 cML_upper2901ProjectionD11Device20_right rIL_upper2901ProjectionD11Device20_right 231 26 31 937700 26594902 = (944819, 27210952) := by decide +kernel
private theorem upper2901ProjectionD11Device20_right_5 : pluckerChunk 101 30 30 10 131 5 15 cML_upper2901ProjectionD11Device20_right rIL_upper2901ProjectionD11Device20_right 231 26 5 944819 27210952 = (944819, 27210952) := by decide +kernel
private theorem upper2901ProjectionD11Device20_right_6 : pluckerChunk 101 30 30 10 131 5 15 cML_upper2901ProjectionD11Device20_right rIL_upper2901ProjectionD11Device20_right 231 5 0 944819 27210952 = (944819, 27210952) := by decide +kernel
private theorem upper2901ProjectionD11Device20_right : pluckerUGFast 101 30 30 10 131 5 = (944819, 27210952) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device20_right root_upper2901ProjectionD11Device20_right cm_upper2901ProjectionD11Device20_right rl_upper2901ProjectionD11Device20_right
  rw [show 30 + 131 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device20_right_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device20_right_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device20_right_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device20_right_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device20_right_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device20_right_5]
  exact upper2901ProjectionD11Device20_right_6
private def cML_upper2901ProjectionD11Device20_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 176, 186, 195, 203, 210, 216, 221, 225, 228, 230]
private def rIL_upper2901ProjectionD11Device20_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215]
private theorem cMF_upper2901ProjectionD11Device20_left : cFastB 30 30 10 131 30 30 = 231 := by decide +kernel
private theorem root_upper2901ProjectionD11Device20_left : Nat.sqrt 231 = 15 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device20_left : buildCMid 30 30 10 131 (nmin (101 + 1) 30) 0 = cML_upper2901ProjectionD11Device20_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device20_left : buildRInf 10 231 200 1 = rIL_upper2901ProjectionD11Device20_left := by decide +kernel
private theorem upper2901ProjectionD11Device20_left_0 : pluckerChunk 101 30 30 10 131 10 15 cML_upper2901ProjectionD11Device20_left rIL_upper2901ProjectionD11Device20_left 231 26 135 0 0 = (137019, 1766489) := by decide +kernel
private theorem upper2901ProjectionD11Device20_left_1 : pluckerChunk 101 30 30 10 131 10 15 cML_upper2901ProjectionD11Device20_left rIL_upper2901ProjectionD11Device20_left 231 26 109 137019 1766489 = (512156, 10383293) := by decide +kernel
private theorem upper2901ProjectionD11Device20_left_2 : pluckerChunk 101 30 30 10 131 10 15 cML_upper2901ProjectionD11Device20_left rIL_upper2901ProjectionD11Device20_left 231 26 83 512156 10383293 = (740423, 21308259) := by decide +kernel
private theorem upper2901ProjectionD11Device20_left_3 : pluckerChunk 101 30 30 10 131 10 15 cML_upper2901ProjectionD11Device20_left rIL_upper2901ProjectionD11Device20_left 231 26 57 740423 21308259 = (814318, 26601955) := by decide +kernel
private theorem upper2901ProjectionD11Device20_left_4 : pluckerChunk 101 30 30 10 131 10 15 cML_upper2901ProjectionD11Device20_left rIL_upper2901ProjectionD11Device20_left 231 26 31 814318 26601955 = (814934, 26659771) := by decide +kernel
private theorem upper2901ProjectionD11Device20_left_5 : pluckerChunk 101 30 30 10 131 10 15 cML_upper2901ProjectionD11Device20_left rIL_upper2901ProjectionD11Device20_left 231 26 5 814934 26659771 = (814934, 26659771) := by decide +kernel
private theorem upper2901ProjectionD11Device20_left_6 : pluckerChunk 101 30 30 10 131 10 15 cML_upper2901ProjectionD11Device20_left rIL_upper2901ProjectionD11Device20_left 231 5 0 814934 26659771 = (814934, 26659771) := by decide +kernel
private theorem upper2901ProjectionD11Device20_left : pluckerUGFast 101 30 30 10 131 10 = (814934, 26659771) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device20_left root_upper2901ProjectionD11Device20_left cm_upper2901ProjectionD11Device20_left rl_upper2901ProjectionD11Device20_left
  rw [show 30 + 131 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device20_left_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device20_left_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device20_left_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device20_left_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device20_left_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device20_left_5]
  exact upper2901ProjectionD11Device20_left_6
theorem upper2901ProjectionD11Device20_ok : proved 2901 3100 upper2901ProjectionD11Device20 := by
  change skewCheck 2901 3100 8500000 10 ⟨74,101,30,30,10,5,107⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device20_count upper2901ProjectionD11Device20_rank upper2901ProjectionD11Device20_left upper2901ProjectionD11Device20_right (by decide +kernel)

def upper2901ProjectionD11Device21 : Device := ⟨⟨80,110,31,31,11,14,293⟩, 8500000, 11⟩
private theorem upper2901ProjectionD11Device21_count : triStatsFast 110 31 31 11 = (24066, 1504020, 465830) := by decide +kernel
private theorem upper2901ProjectionD11Device21_rank_0 : triRankChunk 80 31 31 11 70 41 0 = 225336 := by decide +kernel
private theorem upper2901ProjectionD11Device21_rank_1 : triRankChunk 80 31 31 11 41 0 225336 = 567216 := by decide +kernel
private theorem upper2901ProjectionD11Device21_rank : triRankFastB 80 110 31 31 11 = 567216 := by
  apply triRankFastB_of_chunk
  rw [show 110 + 1 = 70 + 41 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device21_rank_0]
  exact upper2901ProjectionD11Device21_rank_1
private def cML_upper2901ProjectionD11Device21_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_upper2901ProjectionD11Device21_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237]
private theorem cMF_upper2901ProjectionD11Device21_right : cFastB 31 31 11 141 31 31 = 252 := by decide +kernel
private theorem root_upper2901ProjectionD11Device21_right : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device21_right : buildCMid 31 31 11 141 (nmin (110 + 1) 31) 0 = cML_upper2901ProjectionD11Device21_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device21_right : buildRInf 14 252 200 1 = rIL_upper2901ProjectionD11Device21_right := by decide +kernel
private theorem upper2901ProjectionD11Device21_right_0 : pluckerChunk 110 31 31 11 141 14 15 cML_upper2901ProjectionD11Device21_right rIL_upper2901ProjectionD11Device21_right 252 26 146 0 0 = (146477, 2469233) := by decide +kernel
private theorem upper2901ProjectionD11Device21_right_1 : pluckerChunk 110 31 31 11 141 14 15 cML_upper2901ProjectionD11Device21_right rIL_upper2901ProjectionD11Device21_right 252 26 120 146477 2469233 = (584819, 14064502) := by decide +kernel
private theorem upper2901ProjectionD11Device21_right_2 : pluckerChunk 110 31 31 11 141 14 15 cML_upper2901ProjectionD11Device21_right rIL_upper2901ProjectionD11Device21_right 252 26 94 584819 14064502 = (868219, 28597904) := by decide +kernel
private theorem upper2901ProjectionD11Device21_right_3 : pluckerChunk 110 31 31 11 141 14 15 cML_upper2901ProjectionD11Device21_right rIL_upper2901ProjectionD11Device21_right 252 26 68 868219 28597904 = (981523, 37191328) := by decide +kernel
private theorem upper2901ProjectionD11Device21_right_4 : pluckerChunk 110 31 31 11 141 14 15 cML_upper2901ProjectionD11Device21_right rIL_upper2901ProjectionD11Device21_right 252 26 42 981523 37191328 = (985943, 37621316) := by decide +kernel
private theorem upper2901ProjectionD11Device21_right_5 : pluckerChunk 110 31 31 11 141 14 15 cML_upper2901ProjectionD11Device21_right rIL_upper2901ProjectionD11Device21_right 252 26 16 985943 37621316 = (985943, 37621316) := by decide +kernel
private theorem upper2901ProjectionD11Device21_right_6 : pluckerChunk 110 31 31 11 141 14 15 cML_upper2901ProjectionD11Device21_right rIL_upper2901ProjectionD11Device21_right 252 16 0 985943 37621316 = (985943, 37621316) := by decide +kernel
private theorem upper2901ProjectionD11Device21_right : pluckerUGFast 110 31 31 11 141 14 = (985943, 37621316) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device21_right root_upper2901ProjectionD11Device21_right cm_upper2901ProjectionD11Device21_right rl_upper2901ProjectionD11Device21_right
  rw [show 31 + 141 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device21_right_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device21_right_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device21_right_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device21_right_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device21_right_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device21_right_5]
  exact upper2901ProjectionD11Device21_right_6
private def cML_upper2901ProjectionD11Device21_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_upper2901ProjectionD11Device21_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem cMF_upper2901ProjectionD11Device21_left : cFastB 31 31 11 141 31 31 = 252 := by decide +kernel
private theorem root_upper2901ProjectionD11Device21_left : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device21_left : buildCMid 31 31 11 141 (nmin (110 + 1) 31) 0 = cML_upper2901ProjectionD11Device21_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device21_left : buildRInf 11 252 200 1 = rIL_upper2901ProjectionD11Device21_left := by decide +kernel
private theorem upper2901ProjectionD11Device21_left_0 : pluckerChunk 110 31 31 11 141 11 15 cML_upper2901ProjectionD11Device21_left rIL_upper2901ProjectionD11Device21_left 252 26 146 0 0 = (151655, 2101385) := by decide +kernel
private theorem upper2901ProjectionD11Device21_left_1 : pluckerChunk 110 31 31 11 141 11 15 cML_upper2901ProjectionD11Device21_left rIL_upper2901ProjectionD11Device21_left 252 26 120 151655 2101385 = (610115, 12793156) := by decide +kernel
private theorem upper2901ProjectionD11Device21_left_2 : pluckerChunk 110 31 31 11 141 11 15 cML_upper2901ProjectionD11Device21_left rIL_upper2901ProjectionD11Device21_left 252 26 94 610115 12793156 = (914601, 27441504) := by decide +kernel
private theorem upper2901ProjectionD11Device21_left_3 : pluckerChunk 110 31 31 11 141 11 15 cML_upper2901ProjectionD11Device21_left rIL_upper2901ProjectionD11Device21_left 252 26 68 914601 27441504 = (1048774, 37228326) := by decide +kernel
private theorem upper2901ProjectionD11Device21_left_4 : pluckerChunk 110 31 31 11 141 11 15 cML_upper2901ProjectionD11Device21_left rIL_upper2901ProjectionD11Device21_left 252 26 42 1048774 37228326 = (1058420, 38136842) := by decide +kernel
private theorem upper2901ProjectionD11Device21_left_5 : pluckerChunk 110 31 31 11 141 11 15 cML_upper2901ProjectionD11Device21_left rIL_upper2901ProjectionD11Device21_left 252 26 16 1058420 38136842 = (1058420, 38136842) := by decide +kernel
private theorem upper2901ProjectionD11Device21_left_6 : pluckerChunk 110 31 31 11 141 11 15 cML_upper2901ProjectionD11Device21_left rIL_upper2901ProjectionD11Device21_left 252 16 0 1058420 38136842 = (1058420, 38136842) := by decide +kernel
private theorem upper2901ProjectionD11Device21_left : pluckerUGFast 110 31 31 11 141 11 = (1058420, 38136842) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device21_left root_upper2901ProjectionD11Device21_left cm_upper2901ProjectionD11Device21_left rl_upper2901ProjectionD11Device21_left
  rw [show 31 + 141 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device21_left_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device21_left_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device21_left_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device21_left_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device21_left_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device21_left_5]
  exact upper2901ProjectionD11Device21_left_6
theorem upper2901ProjectionD11Device21_ok : proved 2901 3100 upper2901ProjectionD11Device21 := by
  change skewCheck 2901 3100 8500000 11 ⟨80,110,31,31,11,14,293⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device21_count upper2901ProjectionD11Device21_rank upper2901ProjectionD11Device21_left upper2901ProjectionD11Device21_right (by decide +kernel)

def upper2901ProjectionD11Device22 : Device := ⟨⟨81,111,32,32,13,22,279⟩, 239, 3⟩
private theorem upper2901ProjectionD11Device22_count : triStatsFast 111 32 32 13 = (26880, 1699950, 547260) := by decide +kernel
private theorem upper2901ProjectionD11Device22_rank_0 : triRankChunk 81 32 32 13 70 42 0 = 252034 := by decide +kernel
private theorem upper2901ProjectionD11Device22_rank_1 : triRankChunk 81 32 32 13 42 0 252034 = 641164 := by decide +kernel
private theorem upper2901ProjectionD11Device22_rank : triRankFastB 81 111 32 32 13 = 641164 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device22_rank_0]
  exact upper2901ProjectionD11Device22_rank_1
private def cML_upper2901ProjectionD11Device22_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_upper2901ProjectionD11Device22_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_upper2901ProjectionD11Device22_right : cFastB 32 32 13 143 32 32 = 280 := by decide +kernel
private theorem root_upper2901ProjectionD11Device22_right : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device22_right : buildCMid 32 32 13 143 (nmin (111 + 1) 32) 0 = cML_upper2901ProjectionD11Device22_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device22_right : buildRInf 22 280 200 1 = rIL_upper2901ProjectionD11Device22_right := by decide +kernel
private theorem upper2901ProjectionD11Device22_right_0 : pluckerChunk 111 32 32 13 143 22 16 cML_upper2901ProjectionD11Device22_right rIL_upper2901ProjectionD11Device22_right 280 26 149 0 0 = (134638, 3345726) := by decide +kernel
private theorem upper2901ProjectionD11Device22_right_1 : pluckerChunk 111 32 32 13 143 22 16 cML_upper2901ProjectionD11Device22_right rIL_upper2901ProjectionD11Device22_right 280 26 123 134638 3345726 = (569300, 17946174) := by decide +kernel
private theorem upper2901ProjectionD11Device22_right_2 : pluckerChunk 111 32 32 13 143 22 16 cML_upper2901ProjectionD11Device22_right rIL_upper2901ProjectionD11Device22_right 280 26 97 569300 17946174 = (837750, 33511984) := by decide +kernel
private theorem upper2901ProjectionD11Device22_right_3 : pluckerChunk 111 32 32 13 143 22 16 cML_upper2901ProjectionD11Device22_right rIL_upper2901ProjectionD11Device22_right 280 26 71 837750 33511984 = (920084, 40232862) := by decide +kernel
private theorem upper2901ProjectionD11Device22_right_4 : pluckerChunk 111 32 32 13 143 22 16 cML_upper2901ProjectionD11Device22_right rIL_upper2901ProjectionD11Device22_right 280 26 45 920084 40232862 = (920445, 40270701) := by decide +kernel
private theorem upper2901ProjectionD11Device22_right_5 : pluckerChunk 111 32 32 13 143 22 16 cML_upper2901ProjectionD11Device22_right rIL_upper2901ProjectionD11Device22_right 280 26 19 920445 40270701 = (920445, 40270701) := by decide +kernel
private theorem upper2901ProjectionD11Device22_right_6 : pluckerChunk 111 32 32 13 143 22 16 cML_upper2901ProjectionD11Device22_right rIL_upper2901ProjectionD11Device22_right 280 19 0 920445 40270701 = (920445, 40270701) := by decide +kernel
private theorem upper2901ProjectionD11Device22_right : pluckerUGFast 111 32 32 13 143 22 = (920445, 40270701) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device22_right root_upper2901ProjectionD11Device22_right cm_upper2901ProjectionD11Device22_right rl_upper2901ProjectionD11Device22_right
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device22_right_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device22_right_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device22_right_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device22_right_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device22_right_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device22_right_5]
  exact upper2901ProjectionD11Device22_right_6
private def cML_upper2901ProjectionD11Device22_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_upper2901ProjectionD11Device22_left : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271]
private theorem cMF_upper2901ProjectionD11Device22_left : cFastB 32 32 13 143 32 32 = 280 := by decide +kernel
private theorem root_upper2901ProjectionD11Device22_left : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device22_left : buildCMid 32 32 13 143 (nmin (111 + 1) 32) 0 = cML_upper2901ProjectionD11Device22_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device22_left : buildRInf 3 280 200 1 = rIL_upper2901ProjectionD11Device22_left := by decide +kernel
private theorem upper2901ProjectionD11Device22_left_0 : pluckerChunk 111 32 32 13 143 3 16 cML_upper2901ProjectionD11Device22_left rIL_upper2901ProjectionD11Device22_left 280 26 149 0 0 = (167489, 978592) := by decide +kernel
private theorem upper2901ProjectionD11Device22_left_1 : pluckerChunk 111 32 32 13 143 3 16 cML_upper2901ProjectionD11Device22_left rIL_upper2901ProjectionD11Device22_left 280 26 123 167489 978592 = (750487, 8346028) := by decide +kernel
private theorem upper2901ProjectionD11Device22_left_2 : pluckerChunk 111 32 32 13 143 3 16 cML_upper2901ProjectionD11Device22_left rIL_upper2901ProjectionD11Device22_left 280 26 97 750487 8346028 = (1188286, 23635389) := by decide +kernel
private theorem upper2901ProjectionD11Device22_left_3 : pluckerChunk 111 32 32 13 143 3 16 cML_upper2901ProjectionD11Device22_left rIL_upper2901ProjectionD11Device22_left 280 26 71 1188286 23635389 = (1436820, 38598051) := by decide +kernel
private theorem upper2901ProjectionD11Device22_left_4 : pluckerChunk 111 32 32 13 143 3 16 cML_upper2901ProjectionD11Device22_left rIL_upper2901ProjectionD11Device22_left 280 26 45 1436820 38598051 = (1505870, 44339465) := by decide +kernel
private theorem upper2901ProjectionD11Device22_left_5 : pluckerChunk 111 32 32 13 143 3 16 cML_upper2901ProjectionD11Device22_left rIL_upper2901ProjectionD11Device22_left 280 26 19 1505870 44339465 = (1506334, 44387958) := by decide +kernel
private theorem upper2901ProjectionD11Device22_left_6 : pluckerChunk 111 32 32 13 143 3 16 cML_upper2901ProjectionD11Device22_left rIL_upper2901ProjectionD11Device22_left 280 19 0 1506334 44387958 = (1506334, 44387958) := by decide +kernel
private theorem upper2901ProjectionD11Device22_left : pluckerUGFast 111 32 32 13 143 3 = (1506334, 44387958) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device22_left root_upper2901ProjectionD11Device22_left cm_upper2901ProjectionD11Device22_left rl_upper2901ProjectionD11Device22_left
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device22_left_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device22_left_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device22_left_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device22_left_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device22_left_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device22_left_5]
  exact upper2901ProjectionD11Device22_left_6
theorem upper2901ProjectionD11Device22_ok : proved 2901 3100 upper2901ProjectionD11Device22 := by
  change skewCheck 2901 3100 239 3 ⟨81,111,32,32,13,22,279⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device22_count upper2901ProjectionD11Device22_rank upper2901ProjectionD11Device22_left upper2901ProjectionD11Device22_right (by decide +kernel)

def upper2901ProjectionD11Device23 : Device := ⟨⟨75,102,32,32,15,11,95⟩, 179, 2⟩
private theorem upper2901ProjectionD11Device23_count : triStatsFast 102 32 32 15 = (25056, 1471368, 515784) := by decide +kernel
private theorem upper2901ProjectionD11Device23_rank_0 : triRankChunk 75 32 32 15 70 33 0 = 294587 := by decide +kernel
private theorem upper2901ProjectionD11Device23_rank_1 : triRankChunk 75 32 32 15 33 0 294587 = 551219 := by decide +kernel
private theorem upper2901ProjectionD11Device23_rank : triRankFastB 75 102 32 32 15 = 551219 := by
  apply triRankFastB_of_chunk
  rw [show 102 + 1 = 70 + 33 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device23_rank_0]
  exact upper2901ProjectionD11Device23_rank_1
private def cML_upper2901ProjectionD11Device23_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 183, 197, 210, 222, 233, 243, 252, 260, 267, 273, 278, 282, 285, 287]
private def rIL_upper2901ProjectionD11Device23_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286]
private theorem cMF_upper2901ProjectionD11Device23_right : cFastB 32 32 15 134 32 32 = 288 := by decide +kernel
private theorem root_upper2901ProjectionD11Device23_right : Nat.sqrt 288 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device23_right : buildCMid 32 32 15 134 (nmin (102 + 1) 32) 0 = cML_upper2901ProjectionD11Device23_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device23_right : buildRInf 11 288 200 1 = rIL_upper2901ProjectionD11Device23_right := by decide +kernel
private theorem upper2901ProjectionD11Device23_right_0 : pluckerChunk 102 32 32 15 134 11 16 cML_upper2901ProjectionD11Device23_right rIL_upper2901ProjectionD11Device23_right 288 26 140 0 0 = (138096, 1912476) := by decide +kernel
private theorem upper2901ProjectionD11Device23_right_1 : pluckerChunk 102 32 32 15 134 11 16 cML_upper2901ProjectionD11Device23_right rIL_upper2901ProjectionD11Device23_right 288 26 114 138096 1912476 = (600665, 12186760) := by decide +kernel
private theorem upper2901ProjectionD11Device23_right_2 : pluckerChunk 102 32 32 15 134 11 16 cML_upper2901ProjectionD11Device23_right rIL_upper2901ProjectionD11Device23_right 288 26 88 600665 12186760 = (895999, 25897028) := by decide +kernel
private theorem upper2901ProjectionD11Device23_right_3 : pluckerChunk 102 32 32 15 134 11 16 cML_upper2901ProjectionD11Device23_right rIL_upper2901ProjectionD11Device23_right 288 26 62 895999 25897028 = (998430, 33108503) := by decide +kernel
private theorem upper2901ProjectionD11Device23_right_4 : pluckerChunk 102 32 32 15 134 11 16 cML_upper2901ProjectionD11Device23_right rIL_upper2901ProjectionD11Device23_right 288 26 36 998430 33108503 = (1000270, 33277985) := by decide +kernel
private theorem upper2901ProjectionD11Device23_right_5 : pluckerChunk 102 32 32 15 134 11 16 cML_upper2901ProjectionD11Device23_right rIL_upper2901ProjectionD11Device23_right 288 26 10 1000270 33277985 = (1000270, 33277985) := by decide +kernel
private theorem upper2901ProjectionD11Device23_right_6 : pluckerChunk 102 32 32 15 134 11 16 cML_upper2901ProjectionD11Device23_right rIL_upper2901ProjectionD11Device23_right 288 10 0 1000270 33277985 = (1000270, 33277985) := by decide +kernel
private theorem upper2901ProjectionD11Device23_right : pluckerUGFast 102 32 32 15 134 11 = (1000270, 33277985) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device23_right root_upper2901ProjectionD11Device23_right cm_upper2901ProjectionD11Device23_right rl_upper2901ProjectionD11Device23_right
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device23_right_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device23_right_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device23_right_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device23_right_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device23_right_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device23_right_5]
  exact upper2901ProjectionD11Device23_right_6
private def cML_upper2901ProjectionD11Device23_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 183, 197, 210, 222, 233, 243, 252, 260, 267, 273, 278, 282, 285, 287]
private def rIL_upper2901ProjectionD11Device23_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280]
private theorem cMF_upper2901ProjectionD11Device23_left : cFastB 32 32 15 134 32 32 = 288 := by decide +kernel
private theorem root_upper2901ProjectionD11Device23_left : Nat.sqrt 288 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device23_left : buildCMid 32 32 15 134 (nmin (102 + 1) 32) 0 = cML_upper2901ProjectionD11Device23_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device23_left : buildRInf 2 288 200 1 = rIL_upper2901ProjectionD11Device23_left := by decide +kernel
private theorem upper2901ProjectionD11Device23_left_0 : pluckerChunk 102 32 32 15 134 2 16 cML_upper2901ProjectionD11Device23_left rIL_upper2901ProjectionD11Device23_left 288 26 140 0 0 = (153657, 744519) := by decide +kernel
private theorem upper2901ProjectionD11Device23_left_1 : pluckerChunk 102 32 32 15 134 2 16 cML_upper2901ProjectionD11Device23_left rIL_upper2901ProjectionD11Device23_left 288 26 114 153657 744519 = (698563, 6728983) := by decide +kernel
private theorem upper2901ProjectionD11Device23_left_2 : pluckerChunk 102 32 32 15 134 2 16 cML_upper2901ProjectionD11Device23_left rIL_upper2901ProjectionD11Device23_left 288 26 88 698563 6728983 = (1099697, 19689132) := by decide +kernel
private theorem upper2901ProjectionD11Device23_left_3 : pluckerChunk 102 32 32 15 134 2 16 cML_upper2901ProjectionD11Device23_left rIL_upper2901ProjectionD11Device23_left 288 26 62 1099697 19689132 = (1306257, 31509624) := by decide +kernel
private theorem upper2901ProjectionD11Device23_left_4 : pluckerChunk 102 32 32 15 134 2 16 cML_upper2901ProjectionD11Device23_left rIL_upper2901ProjectionD11Device23_left 288 26 36 1306257 31509624 = (1344971, 34561954) := by decide +kernel
private theorem upper2901ProjectionD11Device23_left_5 : pluckerChunk 102 32 32 15 134 2 16 cML_upper2901ProjectionD11Device23_left rIL_upper2901ProjectionD11Device23_left 288 26 10 1344971 34561954 = (1344971, 34561954) := by decide +kernel
private theorem upper2901ProjectionD11Device23_left_6 : pluckerChunk 102 32 32 15 134 2 16 cML_upper2901ProjectionD11Device23_left rIL_upper2901ProjectionD11Device23_left 288 10 0 1344971 34561954 = (1344971, 34561954) := by decide +kernel
private theorem upper2901ProjectionD11Device23_left : pluckerUGFast 102 32 32 15 134 2 = (1344971, 34561954) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device23_left root_upper2901ProjectionD11Device23_left cm_upper2901ProjectionD11Device23_left rl_upper2901ProjectionD11Device23_left
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device23_left_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device23_left_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device23_left_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device23_left_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device23_left_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device23_left_5]
  exact upper2901ProjectionD11Device23_left_6
theorem upper2901ProjectionD11Device23_ok : proved 2901 3100 upper2901ProjectionD11Device23 := by
  change skewCheck 2901 3100 179 2 ⟨75,102,32,32,15,11,95⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device23_count upper2901ProjectionD11Device23_rank upper2901ProjectionD11Device23_left upper2901ProjectionD11Device23_right (by decide +kernel)

def upper2901ProjectionD11Device24 : Device := ⟨⟨60,82,25,25,10,4,70⟩, 179, 2⟩
private theorem upper2901ProjectionD11Device24_count : triStatsFast 82 25 25 10 = (12408, 583528, 196130) := by decide +kernel
private theorem upper2901ProjectionD11Device24_rank_0 : triRankChunk 60 25 25 10 70 13 0 = 195774 := by decide +kernel
private theorem upper2901ProjectionD11Device24_rank_1 : triRankChunk 60 25 25 10 13 0 195774 = 218786 := by decide +kernel
private theorem upper2901ProjectionD11Device24_rank : triRankFastB 60 82 25 25 10 = 218786 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device24_rank_0]
  exact upper2901ProjectionD11Device24_rank_1
private def cML_upper2901ProjectionD11Device24_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_upper2901ProjectionD11Device24_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_upper2901ProjectionD11Device24_right : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_upper2901ProjectionD11Device24_right : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device24_right : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_upper2901ProjectionD11Device24_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device24_right : buildRInf 4 176 200 1 = rIL_upper2901ProjectionD11Device24_right := by decide +kernel
private theorem upper2901ProjectionD11Device24_right_0 : pluckerChunk 82 25 25 10 107 4 13 cML_upper2901ProjectionD11Device24_right rIL_upper2901ProjectionD11Device24_right 176 26 106 0 0 = (114711, 791404) := by decide +kernel
private theorem upper2901ProjectionD11Device24_right_1 : pluckerChunk 82 25 25 10 107 4 13 cML_upper2901ProjectionD11Device24_right rIL_upper2901ProjectionD11Device24_right 176 26 80 114711 791404 = (347532, 5143827) := by decide +kernel
private theorem upper2901ProjectionD11Device24_right_2 : pluckerChunk 82 25 25 10 107 4 13 cML_upper2901ProjectionD11Device24_right rIL_upper2901ProjectionD11Device24_right 176 26 54 347532 5143827 = (462582, 10118667) := by decide +kernel
private theorem upper2901ProjectionD11Device24_right_3 : pluckerChunk 82 25 25 10 107 4 13 cML_upper2901ProjectionD11Device24_right rIL_upper2901ProjectionD11Device24_right 176 26 28 462582 10118667 = (477742, 11088755) := by decide +kernel
private theorem upper2901ProjectionD11Device24_right_4 : pluckerChunk 82 25 25 10 107 4 13 cML_upper2901ProjectionD11Device24_right rIL_upper2901ProjectionD11Device24_right 176 26 2 477742 11088755 = (477742, 11088755) := by decide +kernel
private theorem upper2901ProjectionD11Device24_right_5 : pluckerChunk 82 25 25 10 107 4 13 cML_upper2901ProjectionD11Device24_right rIL_upper2901ProjectionD11Device24_right 176 2 0 477742 11088755 = (477742, 11088755) := by decide +kernel
private theorem upper2901ProjectionD11Device24_right : pluckerUGFast 82 25 25 10 107 4 = (477742, 11088755) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device24_right root_upper2901ProjectionD11Device24_right cm_upper2901ProjectionD11Device24_right rl_upper2901ProjectionD11Device24_right
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device24_right_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device24_right_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device24_right_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device24_right_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device24_right_4]
  exact upper2901ProjectionD11Device24_right_5
private def cML_upper2901ProjectionD11Device24_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_upper2901ProjectionD11Device24_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem cMF_upper2901ProjectionD11Device24_left : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_upper2901ProjectionD11Device24_left : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device24_left : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_upper2901ProjectionD11Device24_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device24_left : buildRInf 2 176 200 1 = rIL_upper2901ProjectionD11Device24_left := by decide +kernel
private theorem upper2901ProjectionD11Device24_left_0 : pluckerChunk 82 25 25 10 107 2 13 cML_upper2901ProjectionD11Device24_left rIL_upper2901ProjectionD11Device24_left 176 26 106 0 0 = (118155, 577864) := by decide +kernel
private theorem upper2901ProjectionD11Device24_left_1 : pluckerChunk 82 25 25 10 107 2 13 cML_upper2901ProjectionD11Device24_left rIL_upper2901ProjectionD11Device24_left 176 26 80 118155 577864 = (366140, 4423998) := by decide +kernel
private theorem upper2901ProjectionD11Device24_left_2 : pluckerChunk 82 25 25 10 107 2 13 cML_upper2901ProjectionD11Device24_left rIL_upper2901ProjectionD11Device24_left 176 26 54 366140 4423998 = (498246, 9663128) := by decide +kernel
private theorem upper2901ProjectionD11Device24_left_3 : pluckerChunk 82 25 25 10 107 2 13 cML_upper2901ProjectionD11Device24_left rIL_upper2901ProjectionD11Device24_left 176 26 28 498246 9663128 = (523246, 11189361) := by decide +kernel
private theorem upper2901ProjectionD11Device24_left_4 : pluckerChunk 82 25 25 10 107 2 13 cML_upper2901ProjectionD11Device24_left rIL_upper2901ProjectionD11Device24_left 176 26 2 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem upper2901ProjectionD11Device24_left_5 : pluckerChunk 82 25 25 10 107 2 13 cML_upper2901ProjectionD11Device24_left rIL_upper2901ProjectionD11Device24_left 176 2 0 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem upper2901ProjectionD11Device24_left : pluckerUGFast 82 25 25 10 107 2 = (523246, 11189361) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device24_left root_upper2901ProjectionD11Device24_left cm_upper2901ProjectionD11Device24_left rl_upper2901ProjectionD11Device24_left
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device24_left_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device24_left_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device24_left_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device24_left_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device24_left_4]
  exact upper2901ProjectionD11Device24_left_5
theorem upper2901ProjectionD11Device24_ok : proved 2901 3100 upper2901ProjectionD11Device24 := by
  change skewCheck 2901 3100 179 2 ⟨60,82,25,25,10,4,70⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device24_count upper2901ProjectionD11Device24_rank upper2901ProjectionD11Device24_left upper2901ProjectionD11Device24_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper2901ProjectionD11Device25 : Device := ⟨⟨44,60,18,18,7,2,90⟩, 119, 1⟩
private theorem upper2901ProjectionD11Device25_count : triStatsFast 60 18 18 7 = (4992, 171400, 56384) := by decide +kernel
private theorem upper2901ProjectionD11Device25_rank_0 : triRankChunk 44 18 18 7 61 0 0 = 65271 := by decide +kernel
private theorem upper2901ProjectionD11Device25_rank : triRankFastB 44 60 18 18 7 = 65271 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device25_rank_0
private def cML_upper2901ProjectionD11Device25_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_upper2901ProjectionD11Device25_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91]
private theorem cMF_upper2901ProjectionD11Device25_right : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_upper2901ProjectionD11Device25_right : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device25_right : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_upper2901ProjectionD11Device25_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device25_right : buildRInf 2 96 200 1 = rIL_upper2901ProjectionD11Device25_right := by decide +kernel
private theorem upper2901ProjectionD11Device25_right_0 : pluckerChunk 60 18 18 7 78 2 9 cML_upper2901ProjectionD11Device25_right rIL_upper2901ProjectionD11Device25_right 96 26 70 0 0 = (65167, 383609) := by decide +kernel
private theorem upper2901ProjectionD11Device25_right_1 : pluckerChunk 60 18 18 7 78 2 9 cML_upper2901ProjectionD11Device25_right rIL_upper2901ProjectionD11Device25_right 96 26 44 65167 383609 = (136482, 1916218) := by decide +kernel
private theorem upper2901ProjectionD11Device25_right_2 : pluckerChunk 60 18 18 7 78 2 9 cML_upper2901ProjectionD11Device25_right rIL_upper2901ProjectionD11Device25_right 96 26 18 136482 1916218 = (148893, 2441401) := by decide +kernel
private theorem upper2901ProjectionD11Device25_right_3 : pluckerChunk 60 18 18 7 78 2 9 cML_upper2901ProjectionD11Device25_right rIL_upper2901ProjectionD11Device25_right 96 18 0 148893 2441401 = (148893, 2441401) := by decide +kernel
private theorem upper2901ProjectionD11Device25_right : pluckerUGFast 60 18 18 7 78 2 = (148893, 2441401) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device25_right root_upper2901ProjectionD11Device25_right cm_upper2901ProjectionD11Device25_right rl_upper2901ProjectionD11Device25_right
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device25_right_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device25_right_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device25_right_2]
  exact upper2901ProjectionD11Device25_right_3
private def cML_upper2901ProjectionD11Device25_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_upper2901ProjectionD11Device25_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_upper2901ProjectionD11Device25_left : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_upper2901ProjectionD11Device25_left : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device25_left : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_upper2901ProjectionD11Device25_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device25_left : buildRInf 1 96 200 1 = rIL_upper2901ProjectionD11Device25_left := by decide +kernel
private theorem upper2901ProjectionD11Device25_left_0 : pluckerChunk 60 18 18 7 78 1 9 cML_upper2901ProjectionD11Device25_left rIL_upper2901ProjectionD11Device25_left 96 26 70 0 0 = (66835, 314362) := by decide +kernel
private theorem upper2901ProjectionD11Device25_left_1 : pluckerChunk 60 18 18 7 78 1 9 cML_upper2901ProjectionD11Device25_left rIL_upper2901ProjectionD11Device25_left 96 26 44 66835 314362 = (143176, 1809293) := by decide +kernel
private theorem upper2901ProjectionD11Device25_left_2 : pluckerChunk 60 18 18 7 78 1 9 cML_upper2901ProjectionD11Device25_left rIL_upper2901ProjectionD11Device25_left 96 26 18 143176 1809293 = (158976, 2454306) := by decide +kernel
private theorem upper2901ProjectionD11Device25_left_3 : pluckerChunk 60 18 18 7 78 1 9 cML_upper2901ProjectionD11Device25_left rIL_upper2901ProjectionD11Device25_left 96 18 0 158976 2454306 = (158976, 2454306) := by decide +kernel
private theorem upper2901ProjectionD11Device25_left : pluckerUGFast 60 18 18 7 78 1 = (158976, 2454306) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device25_left root_upper2901ProjectionD11Device25_left cm_upper2901ProjectionD11Device25_left rl_upper2901ProjectionD11Device25_left
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device25_left_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device25_left_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device25_left_2]
  exact upper2901ProjectionD11Device25_left_3
theorem upper2901ProjectionD11Device25_ok : proved 2901 3100 upper2901ProjectionD11Device25 := by
  change skewCheck 2901 3100 119 1 ⟨44,60,18,18,7,2,90⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device25_count upper2901ProjectionD11Device25_rank upper2901ProjectionD11Device25_left upper2901ProjectionD11Device25_right (by decide +kernel)

def upper2901ProjectionD11Device26 : Device := ⟨⟨39,53,16,16,6,0,62⟩, 119, 1⟩
private theorem upper2901ProjectionD11Device26_count : triStatsFast 53 16 16 6 = (3542, 107492, 35308) := by decide +kernel
private theorem upper2901ProjectionD11Device26_rank_0 : triRankChunk 39 16 16 6 54 0 0 = 41306 := by decide +kernel
private theorem upper2901ProjectionD11Device26_rank : triRankFastB 39 53 16 16 6 = 41306 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device26_rank_0
private def cML_upper2901ProjectionD11Device26_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_upper2901ProjectionD11Device26_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_upper2901ProjectionD11Device26_right : cFastB 16 16 6 69 16 16 = 77 := by decide +kernel
private theorem root_upper2901ProjectionD11Device26_right : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device26_right : buildCMid 16 16 6 69 (nmin (53 + 1) 16) 0 = cML_upper2901ProjectionD11Device26_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device26_right : buildRInf 0 77 200 1 = rIL_upper2901ProjectionD11Device26_right := by decide +kernel
private theorem upper2901ProjectionD11Device26_right_0 : pluckerChunk 53 16 16 6 69 0 8 cML_upper2901ProjectionD11Device26_right rIL_upper2901ProjectionD11Device26_right 77 26 59 0 0 = (51940, 202467) := by decide +kernel
private theorem upper2901ProjectionD11Device26_right_1 : pluckerChunk 53 16 16 6 69 0 8 cML_upper2901ProjectionD11Device26_right rIL_upper2901ProjectionD11Device26_right 77 26 33 51940 202467 = (101411, 1141052) := by decide +kernel
private theorem upper2901ProjectionD11Device26_right_2 : pluckerChunk 53 16 16 6 69 0 8 cML_upper2901ProjectionD11Device26_right rIL_upper2901ProjectionD11Device26_right 77 26 7 101411 1141052 = (107360, 1371795) := by decide +kernel
private theorem upper2901ProjectionD11Device26_right_3 : pluckerChunk 53 16 16 6 69 0 8 cML_upper2901ProjectionD11Device26_right rIL_upper2901ProjectionD11Device26_right 77 7 0 107360 1371795 = (107360, 1371795) := by decide +kernel
private theorem upper2901ProjectionD11Device26_right : pluckerUGFast 53 16 16 6 69 0 = (107360, 1371795) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device26_right root_upper2901ProjectionD11Device26_right cm_upper2901ProjectionD11Device26_right rl_upper2901ProjectionD11Device26_right
  rw [show 16 + 69 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device26_right_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device26_right_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device26_right_2]
  exact upper2901ProjectionD11Device26_right_3
private def cML_upper2901ProjectionD11Device26_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_upper2901ProjectionD11Device26_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_upper2901ProjectionD11Device26_left : cFastB 16 16 6 69 16 16 = 77 := by decide +kernel
private theorem root_upper2901ProjectionD11Device26_left : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device26_left : buildCMid 16 16 6 69 (nmin (53 + 1) 16) 0 = cML_upper2901ProjectionD11Device26_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device26_left : buildRInf 1 77 200 1 = rIL_upper2901ProjectionD11Device26_left := by decide +kernel
private theorem upper2901ProjectionD11Device26_left_0 : pluckerChunk 53 16 16 6 69 1 8 cML_upper2901ProjectionD11Device26_left rIL_upper2901ProjectionD11Device26_left 77 26 59 0 0 = (50273, 262381) := by decide +kernel
private theorem upper2901ProjectionD11Device26_left_1 : pluckerChunk 53 16 16 6 69 1 8 cML_upper2901ProjectionD11Device26_left rIL_upper2901ProjectionD11Device26_left 77 26 33 50273 262381 = (94949, 1207189) := by decide +kernel
private theorem upper2901ProjectionD11Device26_left_2 : pluckerChunk 53 16 16 6 69 1 8 cML_upper2901ProjectionD11Device26_left rIL_upper2901ProjectionD11Device26_left 77 26 7 94949 1207189 = (98848, 1365534) := by decide +kernel
private theorem upper2901ProjectionD11Device26_left_3 : pluckerChunk 53 16 16 6 69 1 8 cML_upper2901ProjectionD11Device26_left rIL_upper2901ProjectionD11Device26_left 77 7 0 98848 1365534 = (98848, 1365534) := by decide +kernel
private theorem upper2901ProjectionD11Device26_left : pluckerUGFast 53 16 16 6 69 1 = (98848, 1365534) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device26_left root_upper2901ProjectionD11Device26_left cm_upper2901ProjectionD11Device26_left rl_upper2901ProjectionD11Device26_left
  rw [show 16 + 69 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device26_left_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device26_left_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device26_left_2]
  exact upper2901ProjectionD11Device26_left_3
theorem upper2901ProjectionD11Device26_ok : proved 2901 3100 upper2901ProjectionD11Device26 := by
  change skewCheck 2901 3100 119 1 ⟨39,53,16,16,6,0,62⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device26_count upper2901ProjectionD11Device26_rank upper2901ProjectionD11Device26_left upper2901ProjectionD11Device26_right (by decide +kernel)

def upper2901ProjectionD11Device27 : Device := ⟨⟨78,107,31,31,12,21,323⟩, 239, 3⟩
private theorem upper2901ProjectionD11Device27_count : triStatsFast 107 31 31 12 = (24050, 1466920, 471120) := by decide +kernel
private theorem upper2901ProjectionD11Device27_rank_0 : triRankChunk 78 31 31 12 70 38 0 = 242683 := by decide +kernel
private theorem upper2901ProjectionD11Device27_rank_1 : triRankChunk 78 31 31 12 38 0 242683 = 551563 := by decide +kernel
private theorem upper2901ProjectionD11Device27_rank : triRankFastB 78 107 31 31 12 = 551563 := by
  apply triRankFastB_of_chunk
  rw [show 107 + 1 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device27_rank_0]
  exact upper2901ProjectionD11Device27_rank_1
private def cML_upper2901ProjectionD11Device27_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_upper2901ProjectionD11Device27_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem cMF_upper2901ProjectionD11Device27_right : cFastB 31 31 12 138 31 31 = 260 := by decide +kernel
private theorem root_upper2901ProjectionD11Device27_right : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device27_right : buildCMid 31 31 12 138 (nmin (107 + 1) 31) 0 = cML_upper2901ProjectionD11Device27_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device27_right : buildRInf 21 260 200 1 = rIL_upper2901ProjectionD11Device27_right := by decide +kernel
private theorem upper2901ProjectionD11Device27_right_0 : pluckerChunk 107 31 31 12 138 21 16 cML_upper2901ProjectionD11Device27_right rIL_upper2901ProjectionD11Device27_right 260 26 143 0 0 = (129451, 3087566) := by decide +kernel
private theorem upper2901ProjectionD11Device27_right_1 : pluckerChunk 107 31 31 12 138 21 16 cML_upper2901ProjectionD11Device27_right rIL_upper2901ProjectionD11Device27_right 260 26 117 129451 3087566 = (516359, 15936841) := by decide +kernel
private theorem upper2901ProjectionD11Device27_right_2 : pluckerChunk 107 31 31 12 138 21 16 cML_upper2901ProjectionD11Device27_right rIL_upper2901ProjectionD11Device27_right 260 26 91 516359 15936841 = (742195, 28994925) := by decide +kernel
private theorem upper2901ProjectionD11Device27_right_3 : pluckerChunk 107 31 31 12 138 21 16 cML_upper2901ProjectionD11Device27_right rIL_upper2901ProjectionD11Device27_right 260 26 65 742195 28994925 = (798832, 33566237) := by decide +kernel
private theorem upper2901ProjectionD11Device27_right_4 : pluckerChunk 107 31 31 12 138 21 16 cML_upper2901ProjectionD11Device27_right rIL_upper2901ProjectionD11Device27_right 260 26 39 798832 33566237 = (798832, 33566237) := by decide +kernel
private theorem upper2901ProjectionD11Device27_right_5 : pluckerChunk 107 31 31 12 138 21 16 cML_upper2901ProjectionD11Device27_right rIL_upper2901ProjectionD11Device27_right 260 26 13 798832 33566237 = (798832, 33566237) := by decide +kernel
private theorem upper2901ProjectionD11Device27_right_6 : pluckerChunk 107 31 31 12 138 21 16 cML_upper2901ProjectionD11Device27_right rIL_upper2901ProjectionD11Device27_right 260 13 0 798832 33566237 = (798832, 33566237) := by decide +kernel
private theorem upper2901ProjectionD11Device27_right : pluckerUGFast 107 31 31 12 138 21 = (798832, 33566237) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device27_right root_upper2901ProjectionD11Device27_right cm_upper2901ProjectionD11Device27_right rl_upper2901ProjectionD11Device27_right
  rw [show 31 + 138 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device27_right_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device27_right_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device27_right_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device27_right_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device27_right_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device27_right_5]
  exact upper2901ProjectionD11Device27_right_6
private def cML_upper2901ProjectionD11Device27_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_upper2901ProjectionD11Device27_left : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254]
private theorem cMF_upper2901ProjectionD11Device27_left : cFastB 31 31 12 138 31 31 = 260 := by decide +kernel
private theorem root_upper2901ProjectionD11Device27_left : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device27_left : buildCMid 31 31 12 138 (nmin (107 + 1) 31) 0 = cML_upper2901ProjectionD11Device27_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device27_left : buildRInf 3 260 200 1 = rIL_upper2901ProjectionD11Device27_left := by decide +kernel
private theorem upper2901ProjectionD11Device27_left_0 : pluckerChunk 107 31 31 12 138 3 16 cML_upper2901ProjectionD11Device27_left rIL_upper2901ProjectionD11Device27_left 260 26 143 0 0 = (160573, 938384) := by decide +kernel
private theorem upper2901ProjectionD11Device27_left_1 : pluckerChunk 107 31 31 12 138 3 16 cML_upper2901ProjectionD11Device27_left rIL_upper2901ProjectionD11Device27_left 260 26 117 160573 938384 = (680469, 7828553) := by decide +kernel
private theorem upper2901ProjectionD11Device27_left_2 : pluckerChunk 107 31 31 12 138 3 16 cML_upper2901ProjectionD11Device27_left rIL_upper2901ProjectionD11Device27_left 260 26 91 680469 7828553 = (1054868, 21348606) := by decide +kernel
private theorem upper2901ProjectionD11Device27_left_3 : pluckerChunk 107 31 31 12 138 3 16 cML_upper2901ProjectionD11Device27_left rIL_upper2901ProjectionD11Device27_left 260 26 65 1054868 21348606 = (1253508, 33509846) := by decide +kernel
private theorem upper2901ProjectionD11Device27_left_4 : pluckerChunk 107 31 31 12 138 3 16 cML_upper2901ProjectionD11Device27_left rIL_upper2901ProjectionD11Device27_left 260 26 39 1253508 33509846 = (1294323, 36906598) := by decide +kernel
private theorem upper2901ProjectionD11Device27_left_5 : pluckerChunk 107 31 31 12 138 3 16 cML_upper2901ProjectionD11Device27_left rIL_upper2901ProjectionD11Device27_left 260 26 13 1294323 36906598 = (1294323, 36906598) := by decide +kernel
private theorem upper2901ProjectionD11Device27_left_6 : pluckerChunk 107 31 31 12 138 3 16 cML_upper2901ProjectionD11Device27_left rIL_upper2901ProjectionD11Device27_left 260 13 0 1294323 36906598 = (1294323, 36906598) := by decide +kernel
private theorem upper2901ProjectionD11Device27_left : pluckerUGFast 107 31 31 12 138 3 = (1294323, 36906598) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device27_left root_upper2901ProjectionD11Device27_left cm_upper2901ProjectionD11Device27_left rl_upper2901ProjectionD11Device27_left
  rw [show 31 + 138 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device27_left_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device27_left_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device27_left_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device27_left_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device27_left_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device27_left_5]
  exact upper2901ProjectionD11Device27_left_6
theorem upper2901ProjectionD11Device27_ok : proved 2901 3100 upper2901ProjectionD11Device27 := by
  change skewCheck 2901 3100 239 3 ⟨78,107,31,31,12,21,323⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device27_count upper2901ProjectionD11Device27_rank upper2901ProjectionD11Device27_left upper2901ProjectionD11Device27_right (by decide +kernel)

def upper2901ProjectionD11Device28 : Device := ⟨⟨49,67,20,20,8,1,55⟩, 119, 1⟩
private theorem upper2901ProjectionD11Device28_count : triStatsFast 67 20 20 8 = (6786, 260052, 85626) := by decide +kernel
private theorem upper2901ProjectionD11Device28_rank_0 : triRankChunk 49 20 20 8 68 0 0 = 98324 := by decide +kernel
private theorem upper2901ProjectionD11Device28_rank : triRankFastB 49 67 20 20 8 = 98324 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device28_rank_0
private def cML_upper2901ProjectionD11Device28_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_upper2901ProjectionD11Device28_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_upper2901ProjectionD11Device28_right : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_upper2901ProjectionD11Device28_right : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device28_right : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_upper2901ProjectionD11Device28_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device28_right : buildRInf 1 117 200 1 = rIL_upper2901ProjectionD11Device28_right := by decide +kernel
private theorem upper2901ProjectionD11Device28_right_0 : pluckerChunk 67 20 20 8 87 1 10 cML_upper2901ProjectionD11Device28_right rIL_upper2901ProjectionD11Device28_right 117 26 81 0 0 = (84219, 363817) := by decide +kernel
private theorem upper2901ProjectionD11Device28_right_1 : pluckerChunk 67 20 20 8 87 1 10 cML_upper2901ProjectionD11Device28_right rIL_upper2901ProjectionD11Device28_right 117 26 55 84219 363817 = (202187, 2467308) := by decide +kernel
private theorem upper2901ProjectionD11Device28_right_2 : pluckerChunk 67 20 20 8 87 1 10 cML_upper2901ProjectionD11Device28_right rIL_upper2901ProjectionD11Device28_right 117 26 29 202187 2467308 = (242339, 4110270) := by decide +kernel
private theorem upper2901ProjectionD11Device28_right_3 : pluckerChunk 67 20 20 8 87 1 10 cML_upper2901ProjectionD11Device28_right rIL_upper2901ProjectionD11Device28_right 117 26 3 242339 4110270 = (242888, 4143363) := by decide +kernel
private theorem upper2901ProjectionD11Device28_right_4 : pluckerChunk 67 20 20 8 87 1 10 cML_upper2901ProjectionD11Device28_right rIL_upper2901ProjectionD11Device28_right 117 3 0 242888 4143363 = (242888, 4143363) := by decide +kernel
private theorem upper2901ProjectionD11Device28_right : pluckerUGFast 67 20 20 8 87 1 = (242888, 4143363) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device28_right root_upper2901ProjectionD11Device28_right cm_upper2901ProjectionD11Device28_right rl_upper2901ProjectionD11Device28_right
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device28_right_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device28_right_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device28_right_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device28_right_3]
  exact upper2901ProjectionD11Device28_right_4
private def cML_upper2901ProjectionD11Device28_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_upper2901ProjectionD11Device28_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_upper2901ProjectionD11Device28_left : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_upper2901ProjectionD11Device28_left : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device28_left : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_upper2901ProjectionD11Device28_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device28_left : buildRInf 1 117 200 1 = rIL_upper2901ProjectionD11Device28_left := by decide +kernel
private theorem upper2901ProjectionD11Device28_left_0 : pluckerChunk 67 20 20 8 87 1 10 cML_upper2901ProjectionD11Device28_left rIL_upper2901ProjectionD11Device28_left 117 26 81 0 0 = (84219, 363817) := by decide +kernel
private theorem upper2901ProjectionD11Device28_left_1 : pluckerChunk 67 20 20 8 87 1 10 cML_upper2901ProjectionD11Device28_left rIL_upper2901ProjectionD11Device28_left 117 26 55 84219 363817 = (202187, 2467308) := by decide +kernel
private theorem upper2901ProjectionD11Device28_left_2 : pluckerChunk 67 20 20 8 87 1 10 cML_upper2901ProjectionD11Device28_left rIL_upper2901ProjectionD11Device28_left 117 26 29 202187 2467308 = (242339, 4110270) := by decide +kernel
private theorem upper2901ProjectionD11Device28_left_3 : pluckerChunk 67 20 20 8 87 1 10 cML_upper2901ProjectionD11Device28_left rIL_upper2901ProjectionD11Device28_left 117 26 3 242339 4110270 = (242888, 4143363) := by decide +kernel
private theorem upper2901ProjectionD11Device28_left_4 : pluckerChunk 67 20 20 8 87 1 10 cML_upper2901ProjectionD11Device28_left rIL_upper2901ProjectionD11Device28_left 117 3 0 242888 4143363 = (242888, 4143363) := by decide +kernel
private theorem upper2901ProjectionD11Device28_left : pluckerUGFast 67 20 20 8 87 1 = (242888, 4143363) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device28_left root_upper2901ProjectionD11Device28_left cm_upper2901ProjectionD11Device28_left rl_upper2901ProjectionD11Device28_left
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device28_left_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device28_left_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device28_left_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device28_left_3]
  exact upper2901ProjectionD11Device28_left_4
theorem upper2901ProjectionD11Device28_ok : proved 2901 3100 upper2901ProjectionD11Device28 := by
  change skewCheck 2901 3100 119 1 ⟨49,67,20,20,8,1,55⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device28_count upper2901ProjectionD11Device28_rank upper2901ProjectionD11Device28_left upper2901ProjectionD11Device28_right (by decide +kernel)

def upper2901ProjectionD11Device29 : Device := ⟨⟨57,78,24,24,9,11,395⟩, 179, 2⟩
private theorem upper2901ProjectionD11Device29_count : triStatsFast 78 24 24 9 = (10720, 480040, 161105) := by decide +kernel
private theorem upper2901ProjectionD11Device29_rank_0 : triRankChunk 57 24 24 9 70 9 0 = 170796 := by decide +kernel
private theorem upper2901ProjectionD11Device29_rank_1 : triRankChunk 57 24 24 9 9 0 170796 = 179211 := by decide +kernel
private theorem upper2901ProjectionD11Device29_rank : triRankFastB 57 78 24 24 9 = 179211 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device29_rank_0]
  exact upper2901ProjectionD11Device29_rank_1
private def cML_upper2901ProjectionD11Device29_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_upper2901ProjectionD11Device29_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144]
private theorem cMF_upper2901ProjectionD11Device29_right : cFastB 24 24 9 102 24 24 = 160 := by decide +kernel
private theorem root_upper2901ProjectionD11Device29_right : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device29_right : buildCMid 24 24 9 102 (nmin (78 + 1) 24) 0 = cML_upper2901ProjectionD11Device29_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device29_right : buildRInf 11 160 200 1 = rIL_upper2901ProjectionD11Device29_right := by decide +kernel
private theorem upper2901ProjectionD11Device29_right_0 : pluckerChunk 78 24 24 9 102 11 12 cML_upper2901ProjectionD11Device29_right rIL_upper2901ProjectionD11Device29_right 160 26 100 0 0 = (94041, 1319579) := by decide +kernel
private theorem upper2901ProjectionD11Device29_right_1 : pluckerChunk 78 24 24 9 102 11 12 cML_upper2901ProjectionD11Device29_right rIL_upper2901ProjectionD11Device29_right 160 26 74 94041 1319579 = (251107, 5714281) := by decide +kernel
private theorem upper2901ProjectionD11Device29_right_2 : pluckerChunk 78 24 24 9 102 11 12 cML_upper2901ProjectionD11Device29_right rIL_upper2901ProjectionD11Device29_right 160 26 48 251107 5714281 = (300928, 8274813) := by decide +kernel
private theorem upper2901ProjectionD11Device29_right_3 : pluckerChunk 78 24 24 9 102 11 12 cML_upper2901ProjectionD11Device29_right rIL_upper2901ProjectionD11Device29_right 160 26 22 300928 8274813 = (301096, 8287118) := by decide +kernel
private theorem upper2901ProjectionD11Device29_right_4 : pluckerChunk 78 24 24 9 102 11 12 cML_upper2901ProjectionD11Device29_right rIL_upper2901ProjectionD11Device29_right 160 22 0 301096 8287118 = (301096, 8287118) := by decide +kernel
private theorem upper2901ProjectionD11Device29_right : pluckerUGFast 78 24 24 9 102 11 = (301096, 8287118) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device29_right root_upper2901ProjectionD11Device29_right cm_upper2901ProjectionD11Device29_right rl_upper2901ProjectionD11Device29_right
  rw [show 24 + 102 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device29_right_0]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device29_right_1]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device29_right_2]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device29_right_3]
  exact upper2901ProjectionD11Device29_right_4
private def cML_upper2901ProjectionD11Device29_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_upper2901ProjectionD11Device29_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147]
private theorem cMF_upper2901ProjectionD11Device29_left : cFastB 24 24 9 102 24 24 = 160 := by decide +kernel
private theorem root_upper2901ProjectionD11Device29_left : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device29_left : buildCMid 24 24 9 102 (nmin (78 + 1) 24) 0 = cML_upper2901ProjectionD11Device29_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device29_left : buildRInf 2 160 200 1 = rIL_upper2901ProjectionD11Device29_left := by decide +kernel
private theorem upper2901ProjectionD11Device29_left_0 : pluckerChunk 78 24 24 9 102 2 12 cML_upper2901ProjectionD11Device29_left rIL_upper2901ProjectionD11Device29_left 160 26 100 0 0 = (109295, 543882) := by decide +kernel
private theorem upper2901ProjectionD11Device29_left_1 : pluckerChunk 78 24 24 9 102 2 12 cML_upper2901ProjectionD11Device29_left rIL_upper2901ProjectionD11Device29_left 160 26 74 109295 543882 = (315698, 3940766) := by decide +kernel
private theorem upper2901ProjectionD11Device29_left_2 : pluckerChunk 78 24 24 9 102 2 12 cML_upper2901ProjectionD11Device29_left rIL_upper2901ProjectionD11Device29_left 160 26 48 315698 3940766 = (415903, 8007326) := by decide +kernel
private theorem upper2901ProjectionD11Device29_left_3 : pluckerChunk 78 24 24 9 102 2 12 cML_upper2901ProjectionD11Device29_left rIL_upper2901ProjectionD11Device29_left 160 26 22 415903 8007326 = (428038, 8747934) := by decide +kernel
private theorem upper2901ProjectionD11Device29_left_4 : pluckerChunk 78 24 24 9 102 2 12 cML_upper2901ProjectionD11Device29_left rIL_upper2901ProjectionD11Device29_left 160 22 0 428038 8747934 = (428038, 8747934) := by decide +kernel
private theorem upper2901ProjectionD11Device29_left : pluckerUGFast 78 24 24 9 102 2 = (428038, 8747934) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device29_left root_upper2901ProjectionD11Device29_left cm_upper2901ProjectionD11Device29_left rl_upper2901ProjectionD11Device29_left
  rw [show 24 + 102 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device29_left_0]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device29_left_1]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device29_left_2]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device29_left_3]
  exact upper2901ProjectionD11Device29_left_4
theorem upper2901ProjectionD11Device29_ok : proved 2901 3100 upper2901ProjectionD11Device29 := by
  change skewCheck 2901 3100 179 2 ⟨57,78,24,24,9,11,395⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device29_count upper2901ProjectionD11Device29_rank upper2901ProjectionD11Device29_left upper2901ProjectionD11Device29_right (by decide +kernel)

def upper2901ProjectionD11Device30 : Device := ⟨⟨60,82,25,25,10,8,119⟩, 179, 2⟩
private theorem upper2901ProjectionD11Device30_count : triStatsFast 82 25 25 10 = (12408, 583528, 196130) := by decide +kernel
private theorem upper2901ProjectionD11Device30_rank_0 : triRankChunk 60 25 25 10 70 13 0 = 195774 := by decide +kernel
private theorem upper2901ProjectionD11Device30_rank_1 : triRankChunk 60 25 25 10 13 0 195774 = 218786 := by decide +kernel
private theorem upper2901ProjectionD11Device30_rank : triRankFastB 60 82 25 25 10 = 218786 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device30_rank_0]
  exact upper2901ProjectionD11Device30_rank_1
private def cML_upper2901ProjectionD11Device30_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_upper2901ProjectionD11Device30_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_upper2901ProjectionD11Device30_right : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_upper2901ProjectionD11Device30_right : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device30_right : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_upper2901ProjectionD11Device30_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device30_right : buildRInf 8 176 200 1 = rIL_upper2901ProjectionD11Device30_right := by decide +kernel
private theorem upper2901ProjectionD11Device30_right_0 : pluckerChunk 82 25 25 10 107 8 13 cML_upper2901ProjectionD11Device30_right rIL_upper2901ProjectionD11Device30_right 176 26 106 0 0 = (107847, 1175724) := by decide +kernel
private theorem upper2901ProjectionD11Device30_right_1 : pluckerChunk 82 25 25 10 107 8 13 cML_upper2901ProjectionD11Device30_right rIL_upper2901ProjectionD11Device30_right 176 26 80 107847 1175724 = (316372, 6153765) := by decide +kernel
private theorem upper2901ProjectionD11Device30_right_2 : pluckerChunk 82 25 25 10 107 8 13 cML_upper2901ProjectionD11Device30_right rIL_upper2901ProjectionD11Device30_right 176 26 54 316372 6153765 = (406036, 10495259) := by decide +kernel
private theorem upper2901ProjectionD11Device30_right_3 : pluckerChunk 82 25 25 10 107 8 13 cML_upper2901ProjectionD11Device30_right rIL_upper2901ProjectionD11Device30_right 176 26 28 406036 10495259 = (411238, 10853086) := by decide +kernel
private theorem upper2901ProjectionD11Device30_right_4 : pluckerChunk 82 25 25 10 107 8 13 cML_upper2901ProjectionD11Device30_right rIL_upper2901ProjectionD11Device30_right 176 26 2 411238 10853086 = (411238, 10853086) := by decide +kernel
private theorem upper2901ProjectionD11Device30_right_5 : pluckerChunk 82 25 25 10 107 8 13 cML_upper2901ProjectionD11Device30_right rIL_upper2901ProjectionD11Device30_right 176 2 0 411238 10853086 = (411238, 10853086) := by decide +kernel
private theorem upper2901ProjectionD11Device30_right : pluckerUGFast 82 25 25 10 107 8 = (411238, 10853086) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device30_right root_upper2901ProjectionD11Device30_right cm_upper2901ProjectionD11Device30_right rl_upper2901ProjectionD11Device30_right
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device30_right_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device30_right_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device30_right_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device30_right_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device30_right_4]
  exact upper2901ProjectionD11Device30_right_5
private def cML_upper2901ProjectionD11Device30_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_upper2901ProjectionD11Device30_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem cMF_upper2901ProjectionD11Device30_left : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_upper2901ProjectionD11Device30_left : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device30_left : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_upper2901ProjectionD11Device30_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device30_left : buildRInf 2 176 200 1 = rIL_upper2901ProjectionD11Device30_left := by decide +kernel
private theorem upper2901ProjectionD11Device30_left_0 : pluckerChunk 82 25 25 10 107 2 13 cML_upper2901ProjectionD11Device30_left rIL_upper2901ProjectionD11Device30_left 176 26 106 0 0 = (118155, 577864) := by decide +kernel
private theorem upper2901ProjectionD11Device30_left_1 : pluckerChunk 82 25 25 10 107 2 13 cML_upper2901ProjectionD11Device30_left rIL_upper2901ProjectionD11Device30_left 176 26 80 118155 577864 = (366140, 4423998) := by decide +kernel
private theorem upper2901ProjectionD11Device30_left_2 : pluckerChunk 82 25 25 10 107 2 13 cML_upper2901ProjectionD11Device30_left rIL_upper2901ProjectionD11Device30_left 176 26 54 366140 4423998 = (498246, 9663128) := by decide +kernel
private theorem upper2901ProjectionD11Device30_left_3 : pluckerChunk 82 25 25 10 107 2 13 cML_upper2901ProjectionD11Device30_left rIL_upper2901ProjectionD11Device30_left 176 26 28 498246 9663128 = (523246, 11189361) := by decide +kernel
private theorem upper2901ProjectionD11Device30_left_4 : pluckerChunk 82 25 25 10 107 2 13 cML_upper2901ProjectionD11Device30_left rIL_upper2901ProjectionD11Device30_left 176 26 2 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem upper2901ProjectionD11Device30_left_5 : pluckerChunk 82 25 25 10 107 2 13 cML_upper2901ProjectionD11Device30_left rIL_upper2901ProjectionD11Device30_left 176 2 0 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem upper2901ProjectionD11Device30_left : pluckerUGFast 82 25 25 10 107 2 = (523246, 11189361) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device30_left root_upper2901ProjectionD11Device30_left cm_upper2901ProjectionD11Device30_left rl_upper2901ProjectionD11Device30_left
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device30_left_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device30_left_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device30_left_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device30_left_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device30_left_4]
  exact upper2901ProjectionD11Device30_left_5
theorem upper2901ProjectionD11Device30_ok : proved 2901 3100 upper2901ProjectionD11Device30 := by
  change skewCheck 2901 3100 179 2 ⟨60,82,25,25,10,8,119⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device30_count upper2901ProjectionD11Device30_rank upper2901ProjectionD11Device30_left upper2901ProjectionD11Device30_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper2901ProjectionD11Device31 : Device := ⟨⟨77,105,31,31,12,21,198⟩, 269, 2⟩
private theorem upper2901ProjectionD11Device31_count : triStatsFast 105 31 31 12 = (23530, 1411540, 460668) := by decide +kernel
private theorem upper2901ProjectionD11Device31_rank_0 : triRankChunk 77 31 31 12 70 36 0 = 253340 := by decide +kernel
private theorem upper2901ProjectionD11Device31_rank_1 : triRankChunk 77 31 31 12 36 0 253340 = 535310 := by decide +kernel
private theorem upper2901ProjectionD11Device31_rank : triRankFastB 77 105 31 31 12 = 535310 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 70 + 36 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device31_rank_0]
  exact upper2901ProjectionD11Device31_rank_1
private def cML_upper2901ProjectionD11Device31_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_upper2901ProjectionD11Device31_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem cMF_upper2901ProjectionD11Device31_right : cFastB 31 31 12 136 31 31 = 260 := by decide +kernel
private theorem root_upper2901ProjectionD11Device31_right : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device31_right : buildCMid 31 31 12 136 (nmin (105 + 1) 31) 0 = cML_upper2901ProjectionD11Device31_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device31_right : buildRInf 21 260 200 1 = rIL_upper2901ProjectionD11Device31_right := by decide +kernel
private theorem upper2901ProjectionD11Device31_right_0 : pluckerChunk 105 31 31 12 136 21 16 cML_upper2901ProjectionD11Device31_right rIL_upper2901ProjectionD11Device31_right 260 26 141 0 0 = (125993, 3005218) := by decide +kernel
private theorem upper2901ProjectionD11Device31_right_1 : pluckerChunk 105 31 31 12 136 21 16 cML_upper2901ProjectionD11Device31_right rIL_upper2901ProjectionD11Device31_right 260 26 115 125993 3005218 = (499771, 15410599) := by decide +kernel
private theorem upper2901ProjectionD11Device31_right_2 : pluckerChunk 105 31 31 12 136 21 16 cML_upper2901ProjectionD11Device31_right rIL_upper2901ProjectionD11Device31_right 260 26 89 499771 15410599 = (712087, 27669755) := by decide +kernel
private theorem upper2901ProjectionD11Device31_right_3 : pluckerChunk 105 31 31 12 136 21 16 cML_upper2901ProjectionD11Device31_right rIL_upper2901ProjectionD11Device31_right 260 26 63 712087 27669755 = (758632, 31403293) := by decide +kernel
private theorem upper2901ProjectionD11Device31_right_4 : pluckerChunk 105 31 31 12 136 21 16 cML_upper2901ProjectionD11Device31_right rIL_upper2901ProjectionD11Device31_right 260 26 37 758632 31403293 = (758632, 31403293) := by decide +kernel
private theorem upper2901ProjectionD11Device31_right_5 : pluckerChunk 105 31 31 12 136 21 16 cML_upper2901ProjectionD11Device31_right rIL_upper2901ProjectionD11Device31_right 260 26 11 758632 31403293 = (758632, 31403293) := by decide +kernel
private theorem upper2901ProjectionD11Device31_right_6 : pluckerChunk 105 31 31 12 136 21 16 cML_upper2901ProjectionD11Device31_right rIL_upper2901ProjectionD11Device31_right 260 11 0 758632 31403293 = (758632, 31403293) := by decide +kernel
private theorem upper2901ProjectionD11Device31_right : pluckerUGFast 105 31 31 12 136 21 = (758632, 31403293) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device31_right root_upper2901ProjectionD11Device31_right cm_upper2901ProjectionD11Device31_right rl_upper2901ProjectionD11Device31_right
  rw [show 31 + 136 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device31_right_0]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device31_right_1]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device31_right_2]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device31_right_3]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device31_right_4]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device31_right_5]
  exact upper2901ProjectionD11Device31_right_6
private def cML_upper2901ProjectionD11Device31_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_upper2901ProjectionD11Device31_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247]
private theorem cMF_upper2901ProjectionD11Device31_left : cFastB 31 31 12 136 31 31 = 260 := by decide +kernel
private theorem root_upper2901ProjectionD11Device31_left : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device31_left : buildCMid 31 31 12 136 (nmin (105 + 1) 31) 0 = cML_upper2901ProjectionD11Device31_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device31_left : buildRInf 2 260 200 1 = rIL_upper2901ProjectionD11Device31_left := by decide +kernel
private theorem upper2901ProjectionD11Device31_left_0 : pluckerChunk 105 31 31 12 136 2 16 cML_upper2901ProjectionD11Device31_left rIL_upper2901ProjectionD11Device31_left 260 26 141 0 0 = (158844, 769488) := by decide +kernel
private theorem upper2901ProjectionD11Device31_left_1 : pluckerChunk 105 31 31 12 136 2 16 cML_upper2901ProjectionD11Device31_left rIL_upper2901ProjectionD11Device31_left 260 26 115 158844 769488 = (675489, 6860628) := by decide +kernel
private theorem upper2901ProjectionD11Device31_left_2 : pluckerChunk 105 31 31 12 136 2 16 cML_upper2901ProjectionD11Device31_left rIL_upper2901ProjectionD11Device31_left 260 26 89 675489 6860628 = (1050628, 19601435) := by decide +kernel
private theorem upper2901ProjectionD11Device31_left_3 : pluckerChunk 105 31 31 12 136 2 16 cML_upper2901ProjectionD11Device31_left rIL_upper2901ProjectionD11Device31_left 260 26 63 1050628 19601435 = (1250022, 31373403) := by decide +kernel
private theorem upper2901ProjectionD11Device31_left_4 : pluckerChunk 105 31 31 12 136 2 16 cML_upper2901ProjectionD11Device31_left rIL_upper2901ProjectionD11Device31_left 260 26 37 1250022 31373403 = (1291921, 34768914) := by decide +kernel
private theorem upper2901ProjectionD11Device31_left_5 : pluckerChunk 105 31 31 12 136 2 16 cML_upper2901ProjectionD11Device31_left rIL_upper2901ProjectionD11Device31_left 260 26 11 1291921 34768914 = (1291921, 34768914) := by decide +kernel
private theorem upper2901ProjectionD11Device31_left_6 : pluckerChunk 105 31 31 12 136 2 16 cML_upper2901ProjectionD11Device31_left rIL_upper2901ProjectionD11Device31_left 260 11 0 1291921 34768914 = (1291921, 34768914) := by decide +kernel
private theorem upper2901ProjectionD11Device31_left : pluckerUGFast 105 31 31 12 136 2 = (1291921, 34768914) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device31_left root_upper2901ProjectionD11Device31_left cm_upper2901ProjectionD11Device31_left rl_upper2901ProjectionD11Device31_left
  rw [show 31 + 136 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device31_left_0]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device31_left_1]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device31_left_2]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device31_left_3]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device31_left_4]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device31_left_5]
  exact upper2901ProjectionD11Device31_left_6
theorem upper2901ProjectionD11Device31_ok : proved 2901 3100 upper2901ProjectionD11Device31 := by
  change skewCheck 2901 3100 269 2 ⟨77,105,31,31,12,21,198⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device31_count upper2901ProjectionD11Device31_rank upper2901ProjectionD11Device31_left upper2901ProjectionD11Device31_right (by decide +kernel)

def upper2901ProjectionD11Device32 : Device := ⟨⟨73,99,31,31,13,8,70⟩, 269, 2⟩
private theorem upper2901ProjectionD11Device32_count : triStatsFast 99 31 31 13 = (22477, 1280657, 443744) := by decide +kernel
private theorem upper2901ProjectionD11Device32_rank_0 : triRankChunk 73 31 31 13 70 30 0 = 281637 := by decide +kernel
private theorem upper2901ProjectionD11Device32_rank_1 : triRankChunk 73 31 31 13 30 0 281637 = 483574 := by decide +kernel
private theorem upper2901ProjectionD11Device32_rank : triRankFastB 73 99 31 31 13 = 483574 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device32_rank_0]
  exact upper2901ProjectionD11Device32_rank_1
private def cML_upper2901ProjectionD11Device32_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_upper2901ProjectionD11Device32_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253]
private theorem cMF_upper2901ProjectionD11Device32_right : cFastB 31 31 13 130 31 31 = 266 := by decide +kernel
private theorem root_upper2901ProjectionD11Device32_right : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device32_right : buildCMid 31 31 13 130 (nmin (99 + 1) 31) 0 = cML_upper2901ProjectionD11Device32_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device32_right : buildRInf 8 266 200 1 = rIL_upper2901ProjectionD11Device32_right := by decide +kernel
private theorem upper2901ProjectionD11Device32_right_0 : pluckerChunk 99 31 31 13 130 8 16 cML_upper2901ProjectionD11Device32_right rIL_upper2901ProjectionD11Device32_right 266 26 135 0 0 = (138096, 1498188) := by decide +kernel
private theorem upper2901ProjectionD11Device32_right_1 : pluckerChunk 99 31 31 13 130 8 16 cML_upper2901ProjectionD11Device32_right rIL_upper2901ProjectionD11Device32_right 266 26 109 138096 1498188 = (572088, 9961252) := by decide +kernel
private theorem upper2901ProjectionD11Device32_right_2 : pluckerChunk 99 31 31 13 130 8 16 cML_upper2901ProjectionD11Device32_right rIL_upper2901ProjectionD11Device32_right 266 26 83 572088 9961252 = (845426, 21927817) := by decide +kernel
private theorem upper2901ProjectionD11Device32_right_3 : pluckerChunk 99 31 31 13 130 8 16 cML_upper2901ProjectionD11Device32_right rIL_upper2901ProjectionD11Device32_right 266 26 57 845426 21927817 = (940718, 28378260) := by decide +kernel
private theorem upper2901ProjectionD11Device32_right_4 : pluckerChunk 99 31 31 13 130 8 16 cML_upper2901ProjectionD11Device32_right rIL_upper2901ProjectionD11Device32_right 266 26 31 940718 28378260 = (942702, 28554742) := by decide +kernel
private theorem upper2901ProjectionD11Device32_right_5 : pluckerChunk 99 31 31 13 130 8 16 cML_upper2901ProjectionD11Device32_right rIL_upper2901ProjectionD11Device32_right 266 26 5 942702 28554742 = (942702, 28554742) := by decide +kernel
private theorem upper2901ProjectionD11Device32_right_6 : pluckerChunk 99 31 31 13 130 8 16 cML_upper2901ProjectionD11Device32_right rIL_upper2901ProjectionD11Device32_right 266 5 0 942702 28554742 = (942702, 28554742) := by decide +kernel
private theorem upper2901ProjectionD11Device32_right : pluckerUGFast 99 31 31 13 130 8 = (942702, 28554742) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device32_right root_upper2901ProjectionD11Device32_right cm_upper2901ProjectionD11Device32_right rl_upper2901ProjectionD11Device32_right
  rw [show 31 + 130 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device32_right_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device32_right_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device32_right_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device32_right_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device32_right_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device32_right_5]
  exact upper2901ProjectionD11Device32_right_6
private def cML_upper2901ProjectionD11Device32_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_upper2901ProjectionD11Device32_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263]
private theorem cMF_upper2901ProjectionD11Device32_left : cFastB 31 31 13 130 31 31 = 266 := by decide +kernel
private theorem root_upper2901ProjectionD11Device32_left : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device32_left : buildCMid 31 31 13 130 (nmin (99 + 1) 31) 0 = cML_upper2901ProjectionD11Device32_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device32_left : buildRInf 2 266 200 1 = rIL_upper2901ProjectionD11Device32_left := by decide +kernel
private theorem upper2901ProjectionD11Device32_left_0 : pluckerChunk 99 31 31 13 130 2 16 cML_upper2901ProjectionD11Device32_left rIL_upper2901ProjectionD11Device32_left 266 26 135 0 0 = (148470, 719550) := by decide +kernel
private theorem upper2901ProjectionD11Device32_left_1 : pluckerChunk 99 31 31 13 130 2 16 cML_upper2901ProjectionD11Device32_left rIL_upper2901ProjectionD11Device32_left 266 26 109 148470 719550 = (637119, 6383042) := by decide +kernel
private theorem upper2901ProjectionD11Device32_left_2 : pluckerChunk 99 31 31 13 130 2 16 cML_upper2901ProjectionD11Device32_left rIL_upper2901ProjectionD11Device32_left 266 26 83 637119 6383042 = (981048, 17933812) := by decide +kernel
private theorem upper2901ProjectionD11Device32_left_3 : pluckerChunk 99 31 31 13 130 2 16 cML_upper2901ProjectionD11Device32_left rIL_upper2901ProjectionD11Device32_left 266 26 57 981048 17933812 = (1145321, 27509263) := by decide +kernel
private theorem upper2901ProjectionD11Device32_left_4 : pluckerChunk 99 31 31 13 130 2 16 cML_upper2901ProjectionD11Device32_left rIL_upper2901ProjectionD11Device32_left 266 26 31 1145321 27509263 = (1167354, 29254706) := by decide +kernel
private theorem upper2901ProjectionD11Device32_left_5 : pluckerChunk 99 31 31 13 130 2 16 cML_upper2901ProjectionD11Device32_left rIL_upper2901ProjectionD11Device32_left 266 26 5 1167354 29254706 = (1167354, 29254706) := by decide +kernel
private theorem upper2901ProjectionD11Device32_left_6 : pluckerChunk 99 31 31 13 130 2 16 cML_upper2901ProjectionD11Device32_left rIL_upper2901ProjectionD11Device32_left 266 5 0 1167354 29254706 = (1167354, 29254706) := by decide +kernel
private theorem upper2901ProjectionD11Device32_left : pluckerUGFast 99 31 31 13 130 2 = (1167354, 29254706) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device32_left root_upper2901ProjectionD11Device32_left cm_upper2901ProjectionD11Device32_left rl_upper2901ProjectionD11Device32_left
  rw [show 31 + 130 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device32_left_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device32_left_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device32_left_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device32_left_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device32_left_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device32_left_5]
  exact upper2901ProjectionD11Device32_left_6
theorem upper2901ProjectionD11Device32_ok : proved 2901 3100 upper2901ProjectionD11Device32 := by
  change skewCheck 2901 3100 269 2 ⟨73,99,31,31,13,8,70⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device32_count upper2901ProjectionD11Device32_rank upper2901ProjectionD11Device32_left upper2901ProjectionD11Device32_right (by decide +kernel)

def upper2901ProjectionD11Device33 : Device := ⟨⟨52,71,21,21,9,2,53⟩, 179, 1⟩
private theorem upper2901ProjectionD11Device33_count : triStatsFast 71 21 21 9 = (7995, 324350, 106885) := by decide +kernel
private theorem upper2901ProjectionD11Device33_rank_0 : triRankChunk 52 21 21 9 70 2 0 = 122989 := by decide +kernel
private theorem upper2901ProjectionD11Device33_rank_1 : triRankChunk 52 21 21 9 2 0 122989 = 123194 := by decide +kernel
private theorem upper2901ProjectionD11Device33_rank : triRankFastB 52 71 21 21 9 = 123194 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device33_rank_0]
  exact upper2901ProjectionD11Device33_rank_1
private def cML_upper2901ProjectionD11Device33_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_upper2901ProjectionD11Device33_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_upper2901ProjectionD11Device33_right : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_upper2901ProjectionD11Device33_right : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device33_right : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_upper2901ProjectionD11Device33_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device33_right : buildRInf 2 130 200 1 = rIL_upper2901ProjectionD11Device33_right := by decide +kernel
private theorem upper2901ProjectionD11Device33_right_0 : pluckerChunk 71 21 21 9 92 2 11 cML_upper2901ProjectionD11Device33_right rIL_upper2901ProjectionD11Device33_right 130 26 87 0 0 = (92665, 483840) := by decide +kernel
private theorem upper2901ProjectionD11Device33_right_1 : pluckerChunk 71 21 21 9 92 2 11 cML_upper2901ProjectionD11Device33_right rIL_upper2901ProjectionD11Device33_right 130 26 61 92665 483840 = (232634, 3115351) := by decide +kernel
private theorem upper2901ProjectionD11Device33_right_2 : pluckerChunk 71 21 21 9 92 2 11 cML_upper2901ProjectionD11Device33_right rIL_upper2901ProjectionD11Device33_right 130 26 35 232634 3115351 = (285520, 5357962) := by decide +kernel
private theorem upper2901ProjectionD11Device33_right_3 : pluckerChunk 71 21 21 9 92 2 11 cML_upper2901ProjectionD11Device33_right rIL_upper2901ProjectionD11Device33_right 130 26 9 285520 5357962 = (287075, 5454020) := by decide +kernel
private theorem upper2901ProjectionD11Device33_right_4 : pluckerChunk 71 21 21 9 92 2 11 cML_upper2901ProjectionD11Device33_right rIL_upper2901ProjectionD11Device33_right 130 9 0 287075 5454020 = (287075, 5454020) := by decide +kernel
private theorem upper2901ProjectionD11Device33_right : pluckerUGFast 71 21 21 9 92 2 = (287075, 5454020) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device33_right root_upper2901ProjectionD11Device33_right cm_upper2901ProjectionD11Device33_right rl_upper2901ProjectionD11Device33_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device33_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device33_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device33_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device33_right_3]
  exact upper2901ProjectionD11Device33_right_4
private def cML_upper2901ProjectionD11Device33_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_upper2901ProjectionD11Device33_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_upper2901ProjectionD11Device33_left : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_upper2901ProjectionD11Device33_left : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device33_left : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_upper2901ProjectionD11Device33_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device33_left : buildRInf 1 130 200 1 = rIL_upper2901ProjectionD11Device33_left := by decide +kernel
private theorem upper2901ProjectionD11Device33_left_0 : pluckerChunk 71 21 21 9 92 1 11 cML_upper2901ProjectionD11Device33_left rIL_upper2901ProjectionD11Device33_left 130 26 87 0 0 = (94391, 391378) := by decide +kernel
private theorem upper2901ProjectionD11Device33_left_1 : pluckerChunk 71 21 21 9 92 1 11 cML_upper2901ProjectionD11Device33_left rIL_upper2901ProjectionD11Device33_left 130 26 61 94391 391378 = (241190, 2867132) := by decide +kernel
private theorem upper2901ProjectionD11Device33_left_2 : pluckerChunk 71 21 21 9 92 1 11 cML_upper2901ProjectionD11Device33_left rIL_upper2901ProjectionD11Device33_left 130 26 35 241190 2867132 = (301176, 5300223) := by decide +kernel
private theorem upper2901ProjectionD11Device33_left_3 : pluckerChunk 71 21 21 9 92 1 11 cML_upper2901ProjectionD11Device33_left rIL_upper2901ProjectionD11Device33_left 130 26 9 301176 5300223 = (304105, 5475618) := by decide +kernel
private theorem upper2901ProjectionD11Device33_left_4 : pluckerChunk 71 21 21 9 92 1 11 cML_upper2901ProjectionD11Device33_left rIL_upper2901ProjectionD11Device33_left 130 9 0 304105 5475618 = (304105, 5475618) := by decide +kernel
private theorem upper2901ProjectionD11Device33_left : pluckerUGFast 71 21 21 9 92 1 = (304105, 5475618) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device33_left root_upper2901ProjectionD11Device33_left cm_upper2901ProjectionD11Device33_left rl_upper2901ProjectionD11Device33_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device33_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device33_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device33_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device33_left_3]
  exact upper2901ProjectionD11Device33_left_4
theorem upper2901ProjectionD11Device33_ok : proved 2901 3100 upper2901ProjectionD11Device33 := by
  change skewCheck 2901 3100 179 1 ⟨52,71,21,21,9,2,53⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device33_count upper2901ProjectionD11Device33_rank upper2901ProjectionD11Device33_left upper2901ProjectionD11Device33_right (by decide +kernel)

def upper2901ProjectionD11Device34 : Device := ⟨⟨39,53,16,16,6,1,76⟩, 89, 0⟩
private theorem upper2901ProjectionD11Device34_count : triStatsFast 53 16 16 6 = (3542, 107492, 35308) := by decide +kernel
private theorem upper2901ProjectionD11Device34_rank_0 : triRankChunk 39 16 16 6 54 0 0 = 41306 := by decide +kernel
private theorem upper2901ProjectionD11Device34_rank : triRankFastB 39 53 16 16 6 = 41306 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device34_rank_0
private def cML_upper2901ProjectionD11Device34_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_upper2901ProjectionD11Device34_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_upper2901ProjectionD11Device34_right : cFastB 16 16 6 69 16 16 = 77 := by decide +kernel
private theorem root_upper2901ProjectionD11Device34_right : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device34_right : buildCMid 16 16 6 69 (nmin (53 + 1) 16) 0 = cML_upper2901ProjectionD11Device34_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device34_right : buildRInf 1 77 200 1 = rIL_upper2901ProjectionD11Device34_right := by decide +kernel
private theorem upper2901ProjectionD11Device34_right_0 : pluckerChunk 53 16 16 6 69 1 8 cML_upper2901ProjectionD11Device34_right rIL_upper2901ProjectionD11Device34_right 77 26 59 0 0 = (50273, 262381) := by decide +kernel
private theorem upper2901ProjectionD11Device34_right_1 : pluckerChunk 53 16 16 6 69 1 8 cML_upper2901ProjectionD11Device34_right rIL_upper2901ProjectionD11Device34_right 77 26 33 50273 262381 = (94949, 1207189) := by decide +kernel
private theorem upper2901ProjectionD11Device34_right_2 : pluckerChunk 53 16 16 6 69 1 8 cML_upper2901ProjectionD11Device34_right rIL_upper2901ProjectionD11Device34_right 77 26 7 94949 1207189 = (98848, 1365534) := by decide +kernel
private theorem upper2901ProjectionD11Device34_right_3 : pluckerChunk 53 16 16 6 69 1 8 cML_upper2901ProjectionD11Device34_right rIL_upper2901ProjectionD11Device34_right 77 7 0 98848 1365534 = (98848, 1365534) := by decide +kernel
private theorem upper2901ProjectionD11Device34_right : pluckerUGFast 53 16 16 6 69 1 = (98848, 1365534) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device34_right root_upper2901ProjectionD11Device34_right cm_upper2901ProjectionD11Device34_right rl_upper2901ProjectionD11Device34_right
  rw [show 16 + 69 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device34_right_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device34_right_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device34_right_2]
  exact upper2901ProjectionD11Device34_right_3
private def cML_upper2901ProjectionD11Device34_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_upper2901ProjectionD11Device34_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_upper2901ProjectionD11Device34_left : cFastB 16 16 6 69 16 16 = 77 := by decide +kernel
private theorem root_upper2901ProjectionD11Device34_left : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device34_left : buildCMid 16 16 6 69 (nmin (53 + 1) 16) 0 = cML_upper2901ProjectionD11Device34_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device34_left : buildRInf 0 77 200 1 = rIL_upper2901ProjectionD11Device34_left := by decide +kernel
private theorem upper2901ProjectionD11Device34_left_0 : pluckerChunk 53 16 16 6 69 0 8 cML_upper2901ProjectionD11Device34_left rIL_upper2901ProjectionD11Device34_left 77 26 59 0 0 = (51940, 202467) := by decide +kernel
private theorem upper2901ProjectionD11Device34_left_1 : pluckerChunk 53 16 16 6 69 0 8 cML_upper2901ProjectionD11Device34_left rIL_upper2901ProjectionD11Device34_left 77 26 33 51940 202467 = (101411, 1141052) := by decide +kernel
private theorem upper2901ProjectionD11Device34_left_2 : pluckerChunk 53 16 16 6 69 0 8 cML_upper2901ProjectionD11Device34_left rIL_upper2901ProjectionD11Device34_left 77 26 7 101411 1141052 = (107360, 1371795) := by decide +kernel
private theorem upper2901ProjectionD11Device34_left_3 : pluckerChunk 53 16 16 6 69 0 8 cML_upper2901ProjectionD11Device34_left rIL_upper2901ProjectionD11Device34_left 77 7 0 107360 1371795 = (107360, 1371795) := by decide +kernel
private theorem upper2901ProjectionD11Device34_left : pluckerUGFast 53 16 16 6 69 0 = (107360, 1371795) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device34_left root_upper2901ProjectionD11Device34_left cm_upper2901ProjectionD11Device34_left rl_upper2901ProjectionD11Device34_left
  rw [show 16 + 69 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device34_left_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device34_left_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device34_left_2]
  exact upper2901ProjectionD11Device34_left_3
theorem upper2901ProjectionD11Device34_ok : proved 2901 3100 upper2901ProjectionD11Device34 := by
  change skewCheck 2901 3100 89 0 ⟨39,53,16,16,6,1,76⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device34_count upper2901ProjectionD11Device34_rank upper2901ProjectionD11Device34_left upper2901ProjectionD11Device34_right (by decide +kernel)

def upper2901ProjectionD11Device35 : Device := ⟨⟨32,44,13,13,5,0,90⟩, 89, 0⟩
private theorem upper2901ProjectionD11Device35_count : triStatsFast 44 13 13 5 = (2079, 52236, 16846) := by decide +kernel
private theorem upper2901ProjectionD11Device35_rank_0 : triRankChunk 32 13 13 5 45 0 0 = 19749 := by decide +kernel
private theorem upper2901ProjectionD11Device35_rank : triRankFastB 32 44 13 13 5 = 19749 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device35_rank_0
private def cML_upper2901ProjectionD11Device35_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_upper2901ProjectionD11Device35_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_upper2901ProjectionD11Device35_right : cFastB 13 13 5 57 13 13 = 54 := by decide +kernel
private theorem root_upper2901ProjectionD11Device35_right : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device35_right : buildCMid 13 13 5 57 (nmin (44 + 1) 13) 0 = cML_upper2901ProjectionD11Device35_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device35_right : buildRInf 0 54 200 1 = rIL_upper2901ProjectionD11Device35_right := by decide +kernel
private theorem upper2901ProjectionD11Device35_right_0 : pluckerChunk 44 13 13 5 57 0 7 cML_upper2901ProjectionD11Device35_right rIL_upper2901ProjectionD11Device35_right 54 26 44 0 0 = (32443, 151891) := by decide +kernel
private theorem upper2901ProjectionD11Device35_right_1 : pluckerChunk 44 13 13 5 57 0 7 cML_upper2901ProjectionD11Device35_right rIL_upper2901ProjectionD11Device35_right 54 26 18 32443 151891 = (51995, 555050) := by decide +kernel
private theorem upper2901ProjectionD11Device35_right_2 : pluckerChunk 44 13 13 5 57 0 7 cML_upper2901ProjectionD11Device35_right rIL_upper2901ProjectionD11Device35_right 54 18 0 51995 555050 = (52199, 563045) := by decide +kernel
private theorem upper2901ProjectionD11Device35_right : pluckerUGFast 44 13 13 5 57 0 = (52199, 563045) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device35_right root_upper2901ProjectionD11Device35_right cm_upper2901ProjectionD11Device35_right rl_upper2901ProjectionD11Device35_right
  rw [show 13 + 57 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device35_right_0]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device35_right_1]
  exact upper2901ProjectionD11Device35_right_2
private def cML_upper2901ProjectionD11Device35_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_upper2901ProjectionD11Device35_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_upper2901ProjectionD11Device35_left : cFastB 13 13 5 57 13 13 = 54 := by decide +kernel
private theorem root_upper2901ProjectionD11Device35_left : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device35_left : buildCMid 13 13 5 57 (nmin (44 + 1) 13) 0 = cML_upper2901ProjectionD11Device35_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device35_left : buildRInf 0 54 200 1 = rIL_upper2901ProjectionD11Device35_left := by decide +kernel
private theorem upper2901ProjectionD11Device35_left_0 : pluckerChunk 44 13 13 5 57 0 7 cML_upper2901ProjectionD11Device35_left rIL_upper2901ProjectionD11Device35_left 54 26 44 0 0 = (32443, 151891) := by decide +kernel
private theorem upper2901ProjectionD11Device35_left_1 : pluckerChunk 44 13 13 5 57 0 7 cML_upper2901ProjectionD11Device35_left rIL_upper2901ProjectionD11Device35_left 54 26 18 32443 151891 = (51995, 555050) := by decide +kernel
private theorem upper2901ProjectionD11Device35_left_2 : pluckerChunk 44 13 13 5 57 0 7 cML_upper2901ProjectionD11Device35_left rIL_upper2901ProjectionD11Device35_left 54 18 0 51995 555050 = (52199, 563045) := by decide +kernel
private theorem upper2901ProjectionD11Device35_left : pluckerUGFast 44 13 13 5 57 0 = (52199, 563045) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device35_left root_upper2901ProjectionD11Device35_left cm_upper2901ProjectionD11Device35_left rl_upper2901ProjectionD11Device35_left
  rw [show 13 + 57 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device35_left_0]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device35_left_1]
  exact upper2901ProjectionD11Device35_left_2
theorem upper2901ProjectionD11Device35_ok : proved 2901 3100 upper2901ProjectionD11Device35 := by
  change skewCheck 2901 3100 89 0 ⟨32,44,13,13,5,0,90⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device35_count upper2901ProjectionD11Device35_rank upper2901ProjectionD11Device35_left upper2901ProjectionD11Device35_right (by decide +kernel)

def upper2901ProjectionD11Device36 : Device := ⟨⟨62,85,24,24,9,16,607⟩, 179, 1⟩
private theorem upper2901ProjectionD11Device36_count : triStatsFast 85 24 24 9 = (11840, 571880, 178430) := by decide +kernel
private theorem upper2901ProjectionD11Device36_rank_0 : triRankChunk 62 24 24 9 70 16 0 = 178905 := by decide +kernel
private theorem upper2901ProjectionD11Device36_rank_1 : triRankChunk 62 24 24 9 16 0 178905 = 217615 := by decide +kernel
private theorem upper2901ProjectionD11Device36_rank : triRankFastB 62 85 24 24 9 = 217615 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device36_rank_0]
  exact upper2901ProjectionD11Device36_rank_1
private def cML_upper2901ProjectionD11Device36_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_upper2901ProjectionD11Device36_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem cMF_upper2901ProjectionD11Device36_right : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem root_upper2901ProjectionD11Device36_right : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device36_right : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_upper2901ProjectionD11Device36_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device36_right : buildRInf 16 160 200 1 = rIL_upper2901ProjectionD11Device36_right := by decide +kernel
private theorem upper2901ProjectionD11Device36_right_0 : pluckerChunk 85 24 24 9 109 16 12 cML_upper2901ProjectionD11Device36_right rIL_upper2901ProjectionD11Device36_right 160 26 107 0 0 = (97407, 1853930) := by decide +kernel
private theorem upper2901ProjectionD11Device36_right_1 : pluckerChunk 85 24 24 9 109 16 12 cML_upper2901ProjectionD11Device36_right rIL_upper2901ProjectionD11Device36_right 160 26 81 97407 1853930 = (262689, 7319884) := by decide +kernel
private theorem upper2901ProjectionD11Device36_right_2 : pluckerChunk 85 24 24 9 109 16 12 cML_upper2901ProjectionD11Device36_right rIL_upper2901ProjectionD11Device36_right 160 26 55 262689 7319884 = (320221, 10592118) := by decide +kernel
private theorem upper2901ProjectionD11Device36_right_3 : pluckerChunk 85 24 24 9 109 16 12 cML_upper2901ProjectionD11Device36_right rIL_upper2901ProjectionD11Device36_right 160 26 29 320221 10592118 = (320797, 10637052) := by decide +kernel
private theorem upper2901ProjectionD11Device36_right_4 : pluckerChunk 85 24 24 9 109 16 12 cML_upper2901ProjectionD11Device36_right rIL_upper2901ProjectionD11Device36_right 160 26 3 320797 10637052 = (320797, 10637052) := by decide +kernel
private theorem upper2901ProjectionD11Device36_right_5 : pluckerChunk 85 24 24 9 109 16 12 cML_upper2901ProjectionD11Device36_right rIL_upper2901ProjectionD11Device36_right 160 3 0 320797 10637052 = (320797, 10637052) := by decide +kernel
private theorem upper2901ProjectionD11Device36_right : pluckerUGFast 85 24 24 9 109 16 = (320797, 10637052) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device36_right root_upper2901ProjectionD11Device36_right cm_upper2901ProjectionD11Device36_right rl_upper2901ProjectionD11Device36_right
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device36_right_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device36_right_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device36_right_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device36_right_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device36_right_4]
  exact upper2901ProjectionD11Device36_right_5
private def cML_upper2901ProjectionD11Device36_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_upper2901ProjectionD11Device36_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153]
private theorem cMF_upper2901ProjectionD11Device36_left : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem root_upper2901ProjectionD11Device36_left : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device36_left : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_upper2901ProjectionD11Device36_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device36_left : buildRInf 1 160 200 1 = rIL_upper2901ProjectionD11Device36_left := by decide +kernel
private theorem upper2901ProjectionD11Device36_left_0 : pluckerChunk 85 24 24 9 109 1 12 cML_upper2901ProjectionD11Device36_left rIL_upper2901ProjectionD11Device36_left 160 26 107 0 0 = (122816, 484900) := by decide +kernel
private theorem upper2901ProjectionD11Device36_left_1 : pluckerChunk 85 24 24 9 109 1 12 cML_upper2901ProjectionD11Device36_left rIL_upper2901ProjectionD11Device36_left 160 26 81 122816 484900 = (366380, 4070321) := by decide +kernel
private theorem upper2901ProjectionD11Device36_left_2 : pluckerChunk 85 24 24 9 109 1 12 cML_upper2901ProjectionD11Device36_left rIL_upper2901ProjectionD11Device36_left 160 26 55 366380 4070321 = (504986, 9467765) := by decide +kernel
private theorem upper2901ProjectionD11Device36_left_3 : pluckerChunk 85 24 24 9 109 1 12 cML_upper2901ProjectionD11Device36_left rIL_upper2901ProjectionD11Device36_left 160 26 29 504986 9467765 = (540587, 11649105) := by decide +kernel
private theorem upper2901ProjectionD11Device36_left_4 : pluckerChunk 85 24 24 9 109 1 12 cML_upper2901ProjectionD11Device36_left rIL_upper2901ProjectionD11Device36_left 160 26 3 540587 11649105 = (540620, 11651825) := by decide +kernel
private theorem upper2901ProjectionD11Device36_left_5 : pluckerChunk 85 24 24 9 109 1 12 cML_upper2901ProjectionD11Device36_left rIL_upper2901ProjectionD11Device36_left 160 3 0 540620 11651825 = (540620, 11651825) := by decide +kernel
private theorem upper2901ProjectionD11Device36_left : pluckerUGFast 85 24 24 9 109 1 = (540620, 11651825) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device36_left root_upper2901ProjectionD11Device36_left cm_upper2901ProjectionD11Device36_left rl_upper2901ProjectionD11Device36_left
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device36_left_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device36_left_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device36_left_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device36_left_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device36_left_4]
  exact upper2901ProjectionD11Device36_left_5
theorem upper2901ProjectionD11Device36_ok : proved 2901 3100 upper2901ProjectionD11Device36 := by
  change skewCheck 2901 3100 179 1 ⟨62,85,24,24,9,16,607⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device36_count upper2901ProjectionD11Device36_rank upper2901ProjectionD11Device36_left upper2901ProjectionD11Device36_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper2901ProjectionD11Device37 : Device := ⟨⟨52,71,21,21,9,10,259⟩, 179, 1⟩
private theorem upper2901ProjectionD11Device37_count : triStatsFast 71 21 21 9 = (7995, 324350, 106885) := by decide +kernel
private theorem upper2901ProjectionD11Device37_rank_0 : triRankChunk 52 21 21 9 70 2 0 = 122989 := by decide +kernel
private theorem upper2901ProjectionD11Device37_rank_1 : triRankChunk 52 21 21 9 2 0 122989 = 123194 := by decide +kernel
private theorem upper2901ProjectionD11Device37_rank : triRankFastB 52 71 21 21 9 = 123194 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device37_rank_0]
  exact upper2901ProjectionD11Device37_rank_1
private def cML_upper2901ProjectionD11Device37_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_upper2901ProjectionD11Device37_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124]
private theorem cMF_upper2901ProjectionD11Device37_right : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_upper2901ProjectionD11Device37_right : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device37_right : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_upper2901ProjectionD11Device37_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device37_right : buildRInf 10 130 200 1 = rIL_upper2901ProjectionD11Device37_right := by decide +kernel
private theorem upper2901ProjectionD11Device37_right_0 : pluckerChunk 71 21 21 9 92 10 11 cML_upper2901ProjectionD11Device37_right rIL_upper2901ProjectionD11Device37_right 130 26 87 0 0 = (79384, 1073113) := by decide +kernel
private theorem upper2901ProjectionD11Device37_right_1 : pluckerChunk 71 21 21 9 92 10 11 cML_upper2901ProjectionD11Device37_right rIL_upper2901ProjectionD11Device37_right 130 26 61 79384 1073113 = (183462, 4099422) := by decide +kernel
private theorem upper2901ProjectionD11Device37_right_2 : pluckerChunk 71 21 21 9 92 10 11 cML_upper2901ProjectionD11Device37_right rIL_upper2901ProjectionD11Device37_right 130 26 35 183462 4099422 = (204672, 5173252) := by decide +kernel
private theorem upper2901ProjectionD11Device37_right_3 : pluckerChunk 71 21 21 9 92 10 11 cML_upper2901ProjectionD11Device37_right rIL_upper2901ProjectionD11Device37_right 130 26 9 204672 5173252 = (204672, 5173252) := by decide +kernel
private theorem upper2901ProjectionD11Device37_right_4 : pluckerChunk 71 21 21 9 92 10 11 cML_upper2901ProjectionD11Device37_right rIL_upper2901ProjectionD11Device37_right 130 9 0 204672 5173252 = (204672, 5173252) := by decide +kernel
private theorem upper2901ProjectionD11Device37_right : pluckerUGFast 71 21 21 9 92 10 = (204672, 5173252) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device37_right root_upper2901ProjectionD11Device37_right cm_upper2901ProjectionD11Device37_right rl_upper2901ProjectionD11Device37_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device37_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device37_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device37_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device37_right_3]
  exact upper2901ProjectionD11Device37_right_4
private def cML_upper2901ProjectionD11Device37_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_upper2901ProjectionD11Device37_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_upper2901ProjectionD11Device37_left : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_upper2901ProjectionD11Device37_left : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device37_left : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_upper2901ProjectionD11Device37_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device37_left : buildRInf 1 130 200 1 = rIL_upper2901ProjectionD11Device37_left := by decide +kernel
private theorem upper2901ProjectionD11Device37_left_0 : pluckerChunk 71 21 21 9 92 1 11 cML_upper2901ProjectionD11Device37_left rIL_upper2901ProjectionD11Device37_left 130 26 87 0 0 = (94391, 391378) := by decide +kernel
private theorem upper2901ProjectionD11Device37_left_1 : pluckerChunk 71 21 21 9 92 1 11 cML_upper2901ProjectionD11Device37_left rIL_upper2901ProjectionD11Device37_left 130 26 61 94391 391378 = (241190, 2867132) := by decide +kernel
private theorem upper2901ProjectionD11Device37_left_2 : pluckerChunk 71 21 21 9 92 1 11 cML_upper2901ProjectionD11Device37_left rIL_upper2901ProjectionD11Device37_left 130 26 35 241190 2867132 = (301176, 5300223) := by decide +kernel
private theorem upper2901ProjectionD11Device37_left_3 : pluckerChunk 71 21 21 9 92 1 11 cML_upper2901ProjectionD11Device37_left rIL_upper2901ProjectionD11Device37_left 130 26 9 301176 5300223 = (304105, 5475618) := by decide +kernel
private theorem upper2901ProjectionD11Device37_left_4 : pluckerChunk 71 21 21 9 92 1 11 cML_upper2901ProjectionD11Device37_left rIL_upper2901ProjectionD11Device37_left 130 9 0 304105 5475618 = (304105, 5475618) := by decide +kernel
private theorem upper2901ProjectionD11Device37_left : pluckerUGFast 71 21 21 9 92 1 = (304105, 5475618) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device37_left root_upper2901ProjectionD11Device37_left cm_upper2901ProjectionD11Device37_left rl_upper2901ProjectionD11Device37_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device37_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device37_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device37_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device37_left_3]
  exact upper2901ProjectionD11Device37_left_4
theorem upper2901ProjectionD11Device37_ok : proved 2901 3100 upper2901ProjectionD11Device37 := by
  change skewCheck 2901 3100 179 1 ⟨52,71,21,21,9,10,259⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device37_count upper2901ProjectionD11Device37_rank upper2901ProjectionD11Device37_left upper2901ProjectionD11Device37_right (by decide +kernel)

def upper2901ProjectionD11Device38 : Device := ⟨⟨52,71,21,21,9,7,119⟩, 179, 1⟩
private theorem upper2901ProjectionD11Device38_count : triStatsFast 71 21 21 9 = (7995, 324350, 106885) := by decide +kernel
private theorem upper2901ProjectionD11Device38_rank_0 : triRankChunk 52 21 21 9 70 2 0 = 122989 := by decide +kernel
private theorem upper2901ProjectionD11Device38_rank_1 : triRankChunk 52 21 21 9 2 0 122989 = 123194 := by decide +kernel
private theorem upper2901ProjectionD11Device38_rank : triRankFastB 52 71 21 21 9 = 123194 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device38_rank_0]
  exact upper2901ProjectionD11Device38_rank_1
private def cML_upper2901ProjectionD11Device38_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_upper2901ProjectionD11Device38_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem cMF_upper2901ProjectionD11Device38_right : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_upper2901ProjectionD11Device38_right : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device38_right : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_upper2901ProjectionD11Device38_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device38_right : buildRInf 7 130 200 1 = rIL_upper2901ProjectionD11Device38_right := by decide +kernel
private theorem upper2901ProjectionD11Device38_right_0 : pluckerChunk 71 21 21 9 92 7 11 cML_upper2901ProjectionD11Device38_right rIL_upper2901ProjectionD11Device38_right 130 26 87 0 0 = (84264, 881776) := by decide +kernel
private theorem upper2901ProjectionD11Device38_right_1 : pluckerChunk 71 21 21 9 92 7 11 cML_upper2901ProjectionD11Device38_right rIL_upper2901ProjectionD11Device38_right 130 26 61 84264 881776 = (199391, 3868316) := by decide +kernel
private theorem upper2901ProjectionD11Device38_right_2 : pluckerChunk 71 21 21 9 92 7 11 cML_upper2901ProjectionD11Device38_right rIL_upper2901ProjectionD11Device38_right 130 26 35 199391 3868316 = (228970, 5296604) := by decide +kernel
private theorem upper2901ProjectionD11Device38_right_3 : pluckerChunk 71 21 21 9 92 7 11 cML_upper2901ProjectionD11Device38_right rIL_upper2901ProjectionD11Device38_right 130 26 9 228970 5296604 = (228970, 5296604) := by decide +kernel
private theorem upper2901ProjectionD11Device38_right_4 : pluckerChunk 71 21 21 9 92 7 11 cML_upper2901ProjectionD11Device38_right rIL_upper2901ProjectionD11Device38_right 130 9 0 228970 5296604 = (228970, 5296604) := by decide +kernel
private theorem upper2901ProjectionD11Device38_right : pluckerUGFast 71 21 21 9 92 7 = (228970, 5296604) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device38_right root_upper2901ProjectionD11Device38_right cm_upper2901ProjectionD11Device38_right rl_upper2901ProjectionD11Device38_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device38_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device38_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device38_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device38_right_3]
  exact upper2901ProjectionD11Device38_right_4
private def cML_upper2901ProjectionD11Device38_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_upper2901ProjectionD11Device38_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_upper2901ProjectionD11Device38_left : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_upper2901ProjectionD11Device38_left : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device38_left : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_upper2901ProjectionD11Device38_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device38_left : buildRInf 1 130 200 1 = rIL_upper2901ProjectionD11Device38_left := by decide +kernel
private theorem upper2901ProjectionD11Device38_left_0 : pluckerChunk 71 21 21 9 92 1 11 cML_upper2901ProjectionD11Device38_left rIL_upper2901ProjectionD11Device38_left 130 26 87 0 0 = (94391, 391378) := by decide +kernel
private theorem upper2901ProjectionD11Device38_left_1 : pluckerChunk 71 21 21 9 92 1 11 cML_upper2901ProjectionD11Device38_left rIL_upper2901ProjectionD11Device38_left 130 26 61 94391 391378 = (241190, 2867132) := by decide +kernel
private theorem upper2901ProjectionD11Device38_left_2 : pluckerChunk 71 21 21 9 92 1 11 cML_upper2901ProjectionD11Device38_left rIL_upper2901ProjectionD11Device38_left 130 26 35 241190 2867132 = (301176, 5300223) := by decide +kernel
private theorem upper2901ProjectionD11Device38_left_3 : pluckerChunk 71 21 21 9 92 1 11 cML_upper2901ProjectionD11Device38_left rIL_upper2901ProjectionD11Device38_left 130 26 9 301176 5300223 = (304105, 5475618) := by decide +kernel
private theorem upper2901ProjectionD11Device38_left_4 : pluckerChunk 71 21 21 9 92 1 11 cML_upper2901ProjectionD11Device38_left rIL_upper2901ProjectionD11Device38_left 130 9 0 304105 5475618 = (304105, 5475618) := by decide +kernel
private theorem upper2901ProjectionD11Device38_left : pluckerUGFast 71 21 21 9 92 1 = (304105, 5475618) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device38_left root_upper2901ProjectionD11Device38_left cm_upper2901ProjectionD11Device38_left rl_upper2901ProjectionD11Device38_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device38_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device38_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device38_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device38_left_3]
  exact upper2901ProjectionD11Device38_left_4
theorem upper2901ProjectionD11Device38_ok : proved 2901 3100 upper2901ProjectionD11Device38 := by
  change skewCheck 2901 3100 179 1 ⟨52,71,21,21,9,7,119⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device38_count upper2901ProjectionD11Device38_rank upper2901ProjectionD11Device38_left upper2901ProjectionD11Device38_right (by decide +kernel)

def upper2901ProjectionD11Device39 : Device := ⟨⟨70,96,28,28,11,19,164⟩, 279, 1⟩
private theorem upper2901ProjectionD11Device39_count : triStatsFast 96 28 28 11 = (17928, 981846, 317470) := by decide +kernel
private theorem upper2901ProjectionD11Device39_rank_0 : triRankChunk 70 28 28 11 70 27 0 = 224500 := by decide +kernel
private theorem upper2901ProjectionD11Device39_rank_1 : triRankChunk 70 28 28 11 27 0 224500 = 369137 := by decide +kernel
private theorem upper2901ProjectionD11Device39_rank : triRankFastB 70 96 28 28 11 = 369137 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device39_rank_0]
  exact upper2901ProjectionD11Device39_rank_1
private def cML_upper2901ProjectionD11Device39_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_upper2901ProjectionD11Device39_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem cMF_upper2901ProjectionD11Device39_right : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_upper2901ProjectionD11Device39_right : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device39_right : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_upper2901ProjectionD11Device39_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device39_right : buildRInf 19 216 200 1 = rIL_upper2901ProjectionD11Device39_right := by decide +kernel
private theorem upper2901ProjectionD11Device39_right_0 : pluckerChunk 96 28 28 11 124 19 14 cML_upper2901ProjectionD11Device39_right rIL_upper2901ProjectionD11Device39_right 216 26 126 0 0 = (113683, 2485907) := by decide +kernel
private theorem upper2901ProjectionD11Device39_right_1 : pluckerChunk 96 28 28 11 124 19 14 cML_upper2901ProjectionD11Device39_right rIL_upper2901ProjectionD11Device39_right 216 26 100 113683 2485907 = (388185, 11538697) := by decide +kernel
private theorem upper2901ProjectionD11Device39_right_2 : pluckerChunk 96 28 28 11 124 19 14 cML_upper2901ProjectionD11Device39_right rIL_upper2901ProjectionD11Device39_right 216 26 74 388185 11538697 = (519017, 19097448) := by decide +kernel
private theorem upper2901ProjectionD11Device39_right_3 : pluckerChunk 96 28 28 11 124 19 14 cML_upper2901ProjectionD11Device39_right rIL_upper2901ProjectionD11Device39_right 216 26 48 519017 19097448 = (532173, 20133206) := by decide +kernel
private theorem upper2901ProjectionD11Device39_right_4 : pluckerChunk 96 28 28 11 124 19 14 cML_upper2901ProjectionD11Device39_right rIL_upper2901ProjectionD11Device39_right 216 26 22 532173 20133206 = (532173, 20133206) := by decide +kernel
private theorem upper2901ProjectionD11Device39_right_5 : pluckerChunk 96 28 28 11 124 19 14 cML_upper2901ProjectionD11Device39_right rIL_upper2901ProjectionD11Device39_right 216 22 0 532173 20133206 = (532173, 20133206) := by decide +kernel
private theorem upper2901ProjectionD11Device39_right : pluckerUGFast 96 28 28 11 124 19 = (532173, 20133206) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device39_right root_upper2901ProjectionD11Device39_right cm_upper2901ProjectionD11Device39_right rl_upper2901ProjectionD11Device39_right
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device39_right_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device39_right_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device39_right_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device39_right_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device39_right_4]
  exact upper2901ProjectionD11Device39_right_5
private def cML_upper2901ProjectionD11Device39_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_upper2901ProjectionD11Device39_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207]
private theorem cMF_upper2901ProjectionD11Device39_left : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_upper2901ProjectionD11Device39_left : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device39_left : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_upper2901ProjectionD11Device39_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device39_left : buildRInf 1 216 200 1 = rIL_upper2901ProjectionD11Device39_left := by decide +kernel
private theorem upper2901ProjectionD11Device39_left_0 : pluckerChunk 96 28 28 11 124 1 14 cML_upper2901ProjectionD11Device39_left rIL_upper2901ProjectionD11Device39_left 216 26 126 0 0 = (144758, 557862) := by decide +kernel
private theorem upper2901ProjectionD11Device39_left_1 : pluckerChunk 96 28 28 11 124 1 14 cML_upper2901ProjectionD11Device39_left rIL_upper2901ProjectionD11Device39_left 216 26 100 144758 557862 = (540309, 5216423) := by decide +kernel
private theorem upper2901ProjectionD11Device39_left_2 : pluckerChunk 96 28 28 11 124 1 14 cML_upper2901ProjectionD11Device39_left rIL_upper2901ProjectionD11Device39_left 216 26 74 540309 5216423 = (804209, 14385037) := by decide +kernel
private theorem upper2901ProjectionD11Device39_left_3 : pluckerChunk 96 28 28 11 124 1 14 cML_upper2901ProjectionD11Device39_left rIL_upper2901ProjectionD11Device39_left 216 26 48 804209 14385037 = (922377, 21381881) := by decide +kernel
private theorem upper2901ProjectionD11Device39_left_4 : pluckerChunk 96 28 28 11 124 1 14 cML_upper2901ProjectionD11Device39_left rIL_upper2901ProjectionD11Device39_left 216 26 22 922377 21381881 = (933834, 22292835) := by decide +kernel
private theorem upper2901ProjectionD11Device39_left_5 : pluckerChunk 96 28 28 11 124 1 14 cML_upper2901ProjectionD11Device39_left rIL_upper2901ProjectionD11Device39_left 216 22 0 933834 22292835 = (933834, 22292835) := by decide +kernel
private theorem upper2901ProjectionD11Device39_left : pluckerUGFast 96 28 28 11 124 1 = (933834, 22292835) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device39_left root_upper2901ProjectionD11Device39_left cm_upper2901ProjectionD11Device39_left rl_upper2901ProjectionD11Device39_left
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device39_left_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device39_left_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device39_left_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device39_left_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device39_left_4]
  exact upper2901ProjectionD11Device39_left_5
theorem upper2901ProjectionD11Device39_ok : proved 2901 3100 upper2901ProjectionD11Device39 := by
  change skewCheck 2901 3100 279 1 ⟨70,96,28,28,11,19,164⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device39_count upper2901ProjectionD11Device39_rank upper2901ProjectionD11Device39_left upper2901ProjectionD11Device39_right (by decide +kernel)

def upper2901ProjectionD11Device40 : Device := ⟨⟨74,101,31,31,13,12,77⟩, 279, 1⟩
private theorem upper2901ProjectionD11Device40_count : triStatsFast 101 31 31 13 = (23009, 1334123, 454538) := by decide +kernel
private theorem upper2901ProjectionD11Device40_rank_0 : triRankChunk 74 31 31 13 70 32 0 = 270253 := by decide +kernel
private theorem upper2901ProjectionD11Device40_rank_1 : triRankChunk 74 31 31 13 32 0 270253 = 499146 := by decide +kernel
private theorem upper2901ProjectionD11Device40_rank : triRankFastB 74 101 31 31 13 = 499146 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device40_rank_0]
  exact upper2901ProjectionD11Device40_rank_1
private def cML_upper2901ProjectionD11Device40_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_upper2901ProjectionD11Device40_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250]
private theorem cMF_upper2901ProjectionD11Device40_right : cFastB 31 31 13 132 31 31 = 266 := by decide +kernel
private theorem root_upper2901ProjectionD11Device40_right : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device40_right : buildCMid 31 31 13 132 (nmin (101 + 1) 31) 0 = cML_upper2901ProjectionD11Device40_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device40_right : buildRInf 12 266 200 1 = rIL_upper2901ProjectionD11Device40_right := by decide +kernel
private theorem upper2901ProjectionD11Device40_right_0 : pluckerChunk 101 31 31 13 132 12 16 cML_upper2901ProjectionD11Device40_right rIL_upper2901ProjectionD11Device40_right 266 26 137 0 0 = (134638, 1999346) := by decide +kernel
private theorem upper2901ProjectionD11Device40_right_1 : pluckerChunk 101 31 31 13 132 12 16 cML_upper2901ProjectionD11Device40_right rIL_upper2901ProjectionD11Device40_right 266 26 111 134638 1999346 = (551723, 11997743) := by decide +kernel
private theorem upper2901ProjectionD11Device40_right_2 : pluckerChunk 101 31 31 13 132 12 16 cML_upper2901ProjectionD11Device40_right rIL_upper2901ProjectionD11Device40_right 266 26 85 551723 11997743 = (805795, 24336238) := by decide +kernel
private theorem upper2901ProjectionD11Device40_right_3 : pluckerChunk 101 31 31 13 132 12 16 cML_upper2901ProjectionD11Device40_right rIL_upper2901ProjectionD11Device40_right 266 26 59 805795 24336238 = (883214, 29917565) := by decide +kernel
private theorem upper2901ProjectionD11Device40_right_4 : pluckerChunk 101 31 31 13 132 12 16 cML_upper2901ProjectionD11Device40_right rIL_upper2901ProjectionD11Device40_right 266 26 33 883214 29917565 = (883590, 29953216) := by decide +kernel
private theorem upper2901ProjectionD11Device40_right_5 : pluckerChunk 101 31 31 13 132 12 16 cML_upper2901ProjectionD11Device40_right rIL_upper2901ProjectionD11Device40_right 266 26 7 883590 29953216 = (883590, 29953216) := by decide +kernel
private theorem upper2901ProjectionD11Device40_right_6 : pluckerChunk 101 31 31 13 132 12 16 cML_upper2901ProjectionD11Device40_right rIL_upper2901ProjectionD11Device40_right 266 7 0 883590 29953216 = (883590, 29953216) := by decide +kernel
private theorem upper2901ProjectionD11Device40_right : pluckerUGFast 101 31 31 13 132 12 = (883590, 29953216) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device40_right root_upper2901ProjectionD11Device40_right cm_upper2901ProjectionD11Device40_right rl_upper2901ProjectionD11Device40_right
  rw [show 31 + 132 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device40_right_0]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device40_right_1]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device40_right_2]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device40_right_3]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device40_right_4]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device40_right_5]
  exact upper2901ProjectionD11Device40_right_6
private def cML_upper2901ProjectionD11Device40_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_upper2901ProjectionD11Device40_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem cMF_upper2901ProjectionD11Device40_left : cFastB 31 31 13 132 31 31 = 266 := by decide +kernel
private theorem root_upper2901ProjectionD11Device40_left : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device40_left : buildCMid 31 31 13 132 (nmin (101 + 1) 31) 0 = cML_upper2901ProjectionD11Device40_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device40_left : buildRInf 1 266 200 1 = rIL_upper2901ProjectionD11Device40_left := by decide +kernel
private theorem upper2901ProjectionD11Device40_left_0 : pluckerChunk 101 31 31 13 132 1 16 cML_upper2901ProjectionD11Device40_left rIL_upper2901ProjectionD11Device40_left 266 26 137 0 0 = (153657, 590862) := by decide +kernel
private theorem upper2901ProjectionD11Device40_left_1 : pluckerChunk 101 31 31 13 132 1 16 cML_upper2901ProjectionD11Device40_left rIL_upper2901ProjectionD11Device40_left 266 26 111 153657 590862 = (666214, 5763924) := by decide +kernel
private theorem upper2901ProjectionD11Device40_left_2 : pluckerChunk 101 31 31 13 132 1 16 cML_upper2901ProjectionD11Device40_left rIL_upper2901ProjectionD11Device40_left 266 26 85 666214 5763924 = (1040281, 17468368) := by decide +kernel
private theorem upper2901ProjectionD11Device40_left_3 : pluckerChunk 101 31 31 13 132 1 16 cML_upper2901ProjectionD11Device40_left rIL_upper2901ProjectionD11Device40_left 266 26 59 1040281 17468368 = (1234646, 28395920) := by decide +kernel
private theorem upper2901ProjectionD11Device40_left_4 : pluckerChunk 101 31 31 13 132 1 16 cML_upper2901ProjectionD11Device40_left rIL_upper2901ProjectionD11Device40_left 266 26 33 1234646 28395920 = (1272385, 31334828) := by decide +kernel
private theorem upper2901ProjectionD11Device40_left_5 : pluckerChunk 101 31 31 13 132 1 16 cML_upper2901ProjectionD11Device40_left rIL_upper2901ProjectionD11Device40_left 266 26 7 1272385 31334828 = (1272385, 31334828) := by decide +kernel
private theorem upper2901ProjectionD11Device40_left_6 : pluckerChunk 101 31 31 13 132 1 16 cML_upper2901ProjectionD11Device40_left rIL_upper2901ProjectionD11Device40_left 266 7 0 1272385 31334828 = (1272385, 31334828) := by decide +kernel
private theorem upper2901ProjectionD11Device40_left : pluckerUGFast 101 31 31 13 132 1 = (1272385, 31334828) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device40_left root_upper2901ProjectionD11Device40_left cm_upper2901ProjectionD11Device40_left rl_upper2901ProjectionD11Device40_left
  rw [show 31 + 132 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device40_left_0]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device40_left_1]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device40_left_2]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device40_left_3]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device40_left_4]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device40_left_5]
  exact upper2901ProjectionD11Device40_left_6
theorem upper2901ProjectionD11Device40_ok : proved 2901 3100 upper2901ProjectionD11Device40 := by
  change skewCheck 2901 3100 279 1 ⟨74,101,31,31,13,12,77⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device40_count upper2901ProjectionD11Device40_rank upper2901ProjectionD11Device40_left upper2901ProjectionD11Device40_right (by decide +kernel)

def upper2901ProjectionD11Device41 : Device := ⟨⟨52,71,21,21,8,3,57⟩, 139, 0⟩
private theorem upper2901ProjectionD11Device41_count : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem upper2901ProjectionD11Device41_rank_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem upper2901ProjectionD11Device41_rank_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
private theorem upper2901ProjectionD11Device41_rank : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device41_rank_0]
  exact upper2901ProjectionD11Device41_rank_1
private def cML_upper2901ProjectionD11Device41_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_upper2901ProjectionD11Device41_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114]
private theorem cMF_upper2901ProjectionD11Device41_right : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_upper2901ProjectionD11Device41_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device41_right : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_upper2901ProjectionD11Device41_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device41_right : buildRInf 3 126 200 1 = rIL_upper2901ProjectionD11Device41_right := by decide +kernel
private theorem upper2901ProjectionD11Device41_right_0 : pluckerChunk 71 21 21 8 92 3 11 cML_upper2901ProjectionD11Device41_right rIL_upper2901ProjectionD11Device41_right 126 26 87 0 0 = (89399, 568596) := by decide +kernel
private theorem upper2901ProjectionD11Device41_right_1 : pluckerChunk 71 21 21 8 92 3 11 cML_upper2901ProjectionD11Device41_right rIL_upper2901ProjectionD11Device41_right 126 26 61 89399 568596 = (218520, 3247131) := by decide +kernel
private theorem upper2901ProjectionD11Device41_right_2 : pluckerChunk 71 21 21 8 92 3 11 cML_upper2901ProjectionD11Device41_right rIL_upper2901ProjectionD11Device41_right 126 26 35 218520 3247131 = (263197, 5221054) := by decide +kernel
private theorem upper2901ProjectionD11Device41_right_3 : pluckerChunk 71 21 21 8 92 3 11 cML_upper2901ProjectionD11Device41_right rIL_upper2901ProjectionD11Device41_right 126 26 9 263197 5221054 = (263823, 5261111) := by decide +kernel
private theorem upper2901ProjectionD11Device41_right_4 : pluckerChunk 71 21 21 8 92 3 11 cML_upper2901ProjectionD11Device41_right rIL_upper2901ProjectionD11Device41_right 126 9 0 263823 5261111 = (263823, 5261111) := by decide +kernel
private theorem upper2901ProjectionD11Device41_right : pluckerUGFast 71 21 21 8 92 3 = (263823, 5261111) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device41_right root_upper2901ProjectionD11Device41_right cm_upper2901ProjectionD11Device41_right rl_upper2901ProjectionD11Device41_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device41_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device41_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device41_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device41_right_3]
  exact upper2901ProjectionD11Device41_right_4
private def cML_upper2901ProjectionD11Device41_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_upper2901ProjectionD11Device41_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_upper2901ProjectionD11Device41_left : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_upper2901ProjectionD11Device41_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device41_left : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_upper2901ProjectionD11Device41_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device41_left : buildRInf 0 126 200 1 = rIL_upper2901ProjectionD11Device41_left := by decide +kernel
private theorem upper2901ProjectionD11Device41_left_0 : pluckerChunk 71 21 21 8 92 0 11 cML_upper2901ProjectionD11Device41_left rIL_upper2901ProjectionD11Device41_left 126 26 87 0 0 = (94516, 294947) := by decide +kernel
private theorem upper2901ProjectionD11Device41_left_1 : pluckerChunk 71 21 21 8 92 0 11 cML_upper2901ProjectionD11Device41_left rIL_upper2901ProjectionD11Device41_left 126 26 61 94516 294947 = (243598, 2520412) := by decide +kernel
private theorem upper2901ProjectionD11Device41_left_2 : pluckerChunk 71 21 21 8 92 0 11 cML_upper2901ProjectionD11Device41_left rIL_upper2901ProjectionD11Device41_left 126 26 35 243598 2520412 = (309172, 5050697) := by decide +kernel
private theorem upper2901ProjectionD11Device41_left_3 : pluckerChunk 71 21 21 8 92 0 11 cML_upper2901ProjectionD11Device41_left rIL_upper2901ProjectionD11Device41_left 126 26 9 309172 5050697 = (313918, 5326452) := by decide +kernel
private theorem upper2901ProjectionD11Device41_left_4 : pluckerChunk 71 21 21 8 92 0 11 cML_upper2901ProjectionD11Device41_left rIL_upper2901ProjectionD11Device41_left 126 9 0 313918 5326452 = (313918, 5326452) := by decide +kernel
private theorem upper2901ProjectionD11Device41_left : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device41_left root_upper2901ProjectionD11Device41_left cm_upper2901ProjectionD11Device41_left rl_upper2901ProjectionD11Device41_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device41_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device41_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device41_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device41_left_3]
  exact upper2901ProjectionD11Device41_left_4
theorem upper2901ProjectionD11Device41_ok : proved 2901 3100 upper2901ProjectionD11Device41 := by
  change skewCheck 2901 3100 139 0 ⟨52,71,21,21,8,3,57⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device41_count upper2901ProjectionD11Device41_rank upper2901ProjectionD11Device41_left upper2901ProjectionD11Device41_right (by decide +kernel)

def upper2901ProjectionD11Device42 : Device := ⟨⟨36,49,15,15,6,1,67⟩, 139, 0⟩
private theorem upper2901ProjectionD11Device42_count : triStatsFast 49 15 15 6 = (2975, 83615, 28000) := by decide +kernel
private theorem upper2901ProjectionD11Device42_rank_0 : triRankChunk 36 15 15 6 50 0 0 = 31933 := by decide +kernel
private theorem upper2901ProjectionD11Device42_rank : triRankFastB 36 49 15 15 6 = 31933 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device42_rank_0
private def cML_upper2901ProjectionD11Device42_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_upper2901ProjectionD11Device42_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_upper2901ProjectionD11Device42_right : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem root_upper2901ProjectionD11Device42_right : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device42_right : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_upper2901ProjectionD11Device42_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device42_right : buildRInf 1 70 200 1 = rIL_upper2901ProjectionD11Device42_right := by decide +kernel
private theorem upper2901ProjectionD11Device42_right_0 : pluckerChunk 49 15 15 6 64 1 8 cML_upper2901ProjectionD11Device42_right rIL_upper2901ProjectionD11Device42_right 70 26 53 0 0 = (42855, 233986) := by decide +kernel
private theorem upper2901ProjectionD11Device42_right_1 : pluckerChunk 49 15 15 6 64 1 8 cML_upper2901ProjectionD11Device42_right rIL_upper2901ProjectionD11Device42_right 70 26 27 42855 233986 = (75265, 931360) := by decide +kernel
private theorem upper2901ProjectionD11Device42_right_2 : pluckerChunk 49 15 15 6 64 1 8 cML_upper2901ProjectionD11Device42_right rIL_upper2901ProjectionD11Device42_right 70 26 1 75265 931360 = (76510, 981611) := by decide +kernel
private theorem upper2901ProjectionD11Device42_right_3 : pluckerChunk 49 15 15 6 64 1 8 cML_upper2901ProjectionD11Device42_right rIL_upper2901ProjectionD11Device42_right 70 1 0 76510 981611 = (76510, 981611) := by decide +kernel
private theorem upper2901ProjectionD11Device42_right : pluckerUGFast 49 15 15 6 64 1 = (76510, 981611) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device42_right root_upper2901ProjectionD11Device42_right cm_upper2901ProjectionD11Device42_right rl_upper2901ProjectionD11Device42_right
  rw [show 15 + 64 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device42_right_0]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device42_right_1]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device42_right_2]
  exact upper2901ProjectionD11Device42_right_3
private def cML_upper2901ProjectionD11Device42_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_upper2901ProjectionD11Device42_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_upper2901ProjectionD11Device42_left : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem root_upper2901ProjectionD11Device42_left : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device42_left : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_upper2901ProjectionD11Device42_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device42_left : buildRInf 0 70 200 1 = rIL_upper2901ProjectionD11Device42_left := by decide +kernel
private theorem upper2901ProjectionD11Device42_left_0 : pluckerChunk 49 15 15 6 64 0 8 cML_upper2901ProjectionD11Device42_left rIL_upper2901ProjectionD11Device42_left 70 26 53 0 0 = (44507, 181936) := by decide +kernel
private theorem upper2901ProjectionD11Device42_left_1 : pluckerChunk 49 15 15 6 64 0 8 cML_upper2901ProjectionD11Device42_left rIL_upper2901ProjectionD11Device42_left 70 26 27 44507 181936 = (81238, 896705) := by decide +kernel
private theorem upper2901ProjectionD11Device42_left_2 : pluckerChunk 49 15 15 6 64 0 8 cML_upper2901ProjectionD11Device42_left rIL_upper2901ProjectionD11Device42_left 70 26 1 81238 896705 = (83574, 986505) := by decide +kernel
private theorem upper2901ProjectionD11Device42_left_3 : pluckerChunk 49 15 15 6 64 0 8 cML_upper2901ProjectionD11Device42_left rIL_upper2901ProjectionD11Device42_left 70 1 0 83574 986505 = (83574, 986505) := by decide +kernel
private theorem upper2901ProjectionD11Device42_left : pluckerUGFast 49 15 15 6 64 0 = (83574, 986505) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device42_left root_upper2901ProjectionD11Device42_left cm_upper2901ProjectionD11Device42_left rl_upper2901ProjectionD11Device42_left
  rw [show 15 + 64 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device42_left_0]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device42_left_1]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device42_left_2]
  exact upper2901ProjectionD11Device42_left_3
theorem upper2901ProjectionD11Device42_ok : proved 2901 3100 upper2901ProjectionD11Device42 := by
  change skewCheck 2901 3100 139 0 ⟨36,49,15,15,6,1,67⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device42_count upper2901ProjectionD11Device42_rank upper2901ProjectionD11Device42_left upper2901ProjectionD11Device42_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper2901ProjectionD11Device43 : Device := ⟨⟨31,42,12,12,5,0,81⟩, 139, 0⟩
private theorem upper2901ProjectionD11Device43_count : triStatsFast 42 12 12 5 = (1776, 42428, 13409) := by decide +kernel
private theorem upper2901ProjectionD11Device43_rank_0 : triRankChunk 31 12 12 5 43 0 0 = 16755 := by decide +kernel
private theorem upper2901ProjectionD11Device43_rank : triRankFastB 31 42 12 12 5 = 16755 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device43_rank_0
private def cML_upper2901ProjectionD11Device43_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_upper2901ProjectionD11Device43_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_upper2901ProjectionD11Device43_right : cFastB 12 12 5 54 12 12 = 48 := by decide +kernel
private theorem root_upper2901ProjectionD11Device43_right : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device43_right : buildCMid 12 12 5 54 (nmin (42 + 1) 12) 0 = cML_upper2901ProjectionD11Device43_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device43_right : buildRInf 0 48 200 1 = rIL_upper2901ProjectionD11Device43_right := by decide +kernel
private theorem upper2901ProjectionD11Device43_right_0 : pluckerChunk 42 12 12 5 54 0 6 cML_upper2901ProjectionD11Device43_right rIL_upper2901ProjectionD11Device43_right 48 26 40 0 0 = (28043, 139483) := by decide +kernel
private theorem upper2901ProjectionD11Device43_right_1 : pluckerChunk 42 12 12 5 54 0 6 cML_upper2901ProjectionD11Device43_right rIL_upper2901ProjectionD11Device43_right 48 26 14 28043 139483 = (42404, 440623) := by decide +kernel
private theorem upper2901ProjectionD11Device43_right_2 : pluckerChunk 42 12 12 5 54 0 6 cML_upper2901ProjectionD11Device43_right rIL_upper2901ProjectionD11Device43_right 48 14 0 42404 440623 = (42428, 441579) := by decide +kernel
private theorem upper2901ProjectionD11Device43_right : pluckerUGFast 42 12 12 5 54 0 = (42428, 441579) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device43_right root_upper2901ProjectionD11Device43_right cm_upper2901ProjectionD11Device43_right rl_upper2901ProjectionD11Device43_right
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device43_right_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device43_right_1]
  exact upper2901ProjectionD11Device43_right_2
private def cML_upper2901ProjectionD11Device43_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_upper2901ProjectionD11Device43_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_upper2901ProjectionD11Device43_left : cFastB 12 12 5 54 12 12 = 48 := by decide +kernel
private theorem root_upper2901ProjectionD11Device43_left : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device43_left : buildCMid 12 12 5 54 (nmin (42 + 1) 12) 0 = cML_upper2901ProjectionD11Device43_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device43_left : buildRInf 0 48 200 1 = rIL_upper2901ProjectionD11Device43_left := by decide +kernel
private theorem upper2901ProjectionD11Device43_left_0 : pluckerChunk 42 12 12 5 54 0 6 cML_upper2901ProjectionD11Device43_left rIL_upper2901ProjectionD11Device43_left 48 26 40 0 0 = (28043, 139483) := by decide +kernel
private theorem upper2901ProjectionD11Device43_left_1 : pluckerChunk 42 12 12 5 54 0 6 cML_upper2901ProjectionD11Device43_left rIL_upper2901ProjectionD11Device43_left 48 26 14 28043 139483 = (42404, 440623) := by decide +kernel
private theorem upper2901ProjectionD11Device43_left_2 : pluckerChunk 42 12 12 5 54 0 6 cML_upper2901ProjectionD11Device43_left rIL_upper2901ProjectionD11Device43_left 48 14 0 42404 440623 = (42428, 441579) := by decide +kernel
private theorem upper2901ProjectionD11Device43_left : pluckerUGFast 42 12 12 5 54 0 = (42428, 441579) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device43_left root_upper2901ProjectionD11Device43_left cm_upper2901ProjectionD11Device43_left rl_upper2901ProjectionD11Device43_left
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device43_left_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device43_left_1]
  exact upper2901ProjectionD11Device43_left_2
theorem upper2901ProjectionD11Device43_ok : proved 2901 3100 upper2901ProjectionD11Device43 := by
  change skewCheck 2901 3100 139 0 ⟨31,42,12,12,5,0,81⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device43_count upper2901ProjectionD11Device43_rank upper2901ProjectionD11Device43_left upper2901ProjectionD11Device43_right (by decide +kernel)

def upper2901ProjectionD11Device44 : Device := ⟨⟨30,41,11,11,4,0,160⟩, 139, 0⟩
private theorem upper2901ProjectionD11Device44_count : triStatsFast 41 11 11 4 = (1460, 33800, 9930) := by decide +kernel
private theorem upper2901ProjectionD11Device44_rank_0 : triRankChunk 30 11 11 4 42 0 0 = 13330 := by decide +kernel
private theorem upper2901ProjectionD11Device44_rank : triRankFastB 30 41 11 11 4 = 13330 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device44_rank_0
private def cML_upper2901ProjectionD11Device44_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_upper2901ProjectionD11Device44_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_upper2901ProjectionD11Device44_right : cFastB 11 11 4 52 11 11 = 40 := by decide +kernel
private theorem root_upper2901ProjectionD11Device44_right : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device44_right : buildCMid 11 11 4 52 (nmin (41 + 1) 11) 0 = cML_upper2901ProjectionD11Device44_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device44_right : buildRInf 0 40 200 1 = rIL_upper2901ProjectionD11Device44_right := by decide +kernel
private theorem upper2901ProjectionD11Device44_right_0 : pluckerChunk 41 11 11 4 52 0 6 cML_upper2901ProjectionD11Device44_right rIL_upper2901ProjectionD11Device44_right 40 26 37 0 0 = (23491, 127342) := by decide +kernel
private theorem upper2901ProjectionD11Device44_right_1 : pluckerChunk 41 11 11 4 52 0 6 cML_upper2901ProjectionD11Device44_right rIL_upper2901ProjectionD11Device44_right 40 26 11 23491 127342 = (33765, 350227) := by decide +kernel
private theorem upper2901ProjectionD11Device44_right_2 : pluckerChunk 41 11 11 4 52 0 6 cML_upper2901ProjectionD11Device44_right rIL_upper2901ProjectionD11Device44_right 40 11 0 33765 350227 = (33765, 350227) := by decide +kernel
private theorem upper2901ProjectionD11Device44_right : pluckerUGFast 41 11 11 4 52 0 = (33765, 350227) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device44_right root_upper2901ProjectionD11Device44_right cm_upper2901ProjectionD11Device44_right rl_upper2901ProjectionD11Device44_right
  rw [show 11 + 52 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device44_right_0]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device44_right_1]
  exact upper2901ProjectionD11Device44_right_2
private def cML_upper2901ProjectionD11Device44_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_upper2901ProjectionD11Device44_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_upper2901ProjectionD11Device44_left : cFastB 11 11 4 52 11 11 = 40 := by decide +kernel
private theorem root_upper2901ProjectionD11Device44_left : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device44_left : buildCMid 11 11 4 52 (nmin (41 + 1) 11) 0 = cML_upper2901ProjectionD11Device44_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device44_left : buildRInf 0 40 200 1 = rIL_upper2901ProjectionD11Device44_left := by decide +kernel
private theorem upper2901ProjectionD11Device44_left_0 : pluckerChunk 41 11 11 4 52 0 6 cML_upper2901ProjectionD11Device44_left rIL_upper2901ProjectionD11Device44_left 40 26 37 0 0 = (23491, 127342) := by decide +kernel
private theorem upper2901ProjectionD11Device44_left_1 : pluckerChunk 41 11 11 4 52 0 6 cML_upper2901ProjectionD11Device44_left rIL_upper2901ProjectionD11Device44_left 40 26 11 23491 127342 = (33765, 350227) := by decide +kernel
private theorem upper2901ProjectionD11Device44_left_2 : pluckerChunk 41 11 11 4 52 0 6 cML_upper2901ProjectionD11Device44_left rIL_upper2901ProjectionD11Device44_left 40 11 0 33765 350227 = (33765, 350227) := by decide +kernel
private theorem upper2901ProjectionD11Device44_left : pluckerUGFast 41 11 11 4 52 0 = (33765, 350227) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device44_left root_upper2901ProjectionD11Device44_left cm_upper2901ProjectionD11Device44_left rl_upper2901ProjectionD11Device44_left
  rw [show 11 + 52 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device44_left_0]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device44_left_1]
  exact upper2901ProjectionD11Device44_left_2
theorem upper2901ProjectionD11Device44_ok : proved 2901 3100 upper2901ProjectionD11Device44 := by
  change skewCheck 2901 3100 139 0 ⟨30,41,11,11,4,0,160⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device44_count upper2901ProjectionD11Device44_rank upper2901ProjectionD11Device44_left upper2901ProjectionD11Device44_right (by decide +kernel)

def upper2901ProjectionD11Device45 : Device := ⟨⟨59,81,23,23,8,15,441⟩, 279, 1⟩
private theorem upper2901ProjectionD11Device45_count : triStatsFast 81 23 23 8 = (10152, 467520, 144876) := by decide +kernel
private theorem upper2901ProjectionD11Device45_rank_0 : triRankChunk 59 23 23 8 70 12 0 = 159312 := by decide +kernel
private theorem upper2901ProjectionD11Device45_rank_1 : triRankChunk 59 23 23 8 12 0 159312 = 177300 := by decide +kernel
private theorem upper2901ProjectionD11Device45_rank : triRankFastB 59 81 23 23 8 = 177300 := by
  apply triRankFastB_of_chunk
  rw [show 81 + 1 = 70 + 12 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device45_rank_0]
  exact upper2901ProjectionD11Device45_rank_1
private def cML_upper2901ProjectionD11Device45_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_upper2901ProjectionD11Device45_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127]
private theorem cMF_upper2901ProjectionD11Device45_right : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_upper2901ProjectionD11Device45_right : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device45_right : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_upper2901ProjectionD11Device45_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device45_right : buildRInf 15 144 200 1 = rIL_upper2901ProjectionD11Device45_right := by decide +kernel
private theorem upper2901ProjectionD11Device45_right_0 : pluckerChunk 81 23 23 8 104 15 12 cML_upper2901ProjectionD11Device45_right rIL_upper2901ProjectionD11Device45_right 144 26 101 0 0 = (89352, 1629689) := by decide +kernel
private theorem upper2901ProjectionD11Device45_right_1 : pluckerChunk 81 23 23 8 104 15 12 cML_upper2901ProjectionD11Device45_right rIL_upper2901ProjectionD11Device45_right 144 26 75 89352 1629689 = (224968, 6099479) := by decide +kernel
private theorem upper2901ProjectionD11Device45_right_2 : pluckerChunk 81 23 23 8 104 15 12 cML_upper2901ProjectionD11Device45_right rIL_upper2901ProjectionD11Device45_right 144 26 49 224968 6099479 = (264536, 8315178) := by decide +kernel
private theorem upper2901ProjectionD11Device45_right_3 : pluckerChunk 81 23 23 8 104 15 12 cML_upper2901ProjectionD11Device45_right rIL_upper2901ProjectionD11Device45_right 144 26 23 264536 8315178 = (264553, 8316519) := by decide +kernel
private theorem upper2901ProjectionD11Device45_right_4 : pluckerChunk 81 23 23 8 104 15 12 cML_upper2901ProjectionD11Device45_right rIL_upper2901ProjectionD11Device45_right 144 23 0 264553 8316519 = (264553, 8316519) := by decide +kernel
private theorem upper2901ProjectionD11Device45_right : pluckerUGFast 81 23 23 8 104 15 = (264553, 8316519) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device45_right root_upper2901ProjectionD11Device45_right cm_upper2901ProjectionD11Device45_right rl_upper2901ProjectionD11Device45_right
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device45_right_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device45_right_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device45_right_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device45_right_3]
  exact upper2901ProjectionD11Device45_right_4
private def cML_upper2901ProjectionD11Device45_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_upper2901ProjectionD11Device45_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem cMF_upper2901ProjectionD11Device45_left : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_upper2901ProjectionD11Device45_left : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device45_left : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_upper2901ProjectionD11Device45_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device45_left : buildRInf 1 144 200 1 = rIL_upper2901ProjectionD11Device45_left := by decide +kernel
private theorem upper2901ProjectionD11Device45_left_0 : pluckerChunk 81 23 23 8 104 1 12 cML_upper2901ProjectionD11Device45_left rIL_upper2901ProjectionD11Device45_left 144 26 101 0 0 = (112485, 457703) := by decide +kernel
private theorem upper2901ProjectionD11Device45_left_1 : pluckerChunk 81 23 23 8 104 1 12 cML_upper2901ProjectionD11Device45_left rIL_upper2901ProjectionD11Device45_left 144 26 75 112485 457703 = (314404, 3632348) := by decide +kernel
private theorem upper2901ProjectionD11Device45_left_2 : pluckerChunk 81 23 23 8 104 1 12 cML_upper2901ProjectionD11Device45_left rIL_upper2901ProjectionD11Device45_left 144 26 49 314404 3632348 = (421004, 7898896) := by decide +kernel
private theorem upper2901ProjectionD11Device45_left_3 : pluckerChunk 81 23 23 8 104 1 12 cML_upper2901ProjectionD11Device45_left rIL_upper2901ProjectionD11Device45_left 144 26 23 421004 7898896 = (440330, 9081902) := by decide +kernel
private theorem upper2901ProjectionD11Device45_left_4 : pluckerChunk 81 23 23 8 104 1 12 cML_upper2901ProjectionD11Device45_left rIL_upper2901ProjectionD11Device45_left 144 23 0 440330 9081902 = (440330, 9081902) := by decide +kernel
private theorem upper2901ProjectionD11Device45_left : pluckerUGFast 81 23 23 8 104 1 = (440330, 9081902) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device45_left root_upper2901ProjectionD11Device45_left cm_upper2901ProjectionD11Device45_left rl_upper2901ProjectionD11Device45_left
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device45_left_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device45_left_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device45_left_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device45_left_3]
  exact upper2901ProjectionD11Device45_left_4
theorem upper2901ProjectionD11Device45_ok : proved 2901 3100 upper2901ProjectionD11Device45 := by
  change skewCheck 2901 3100 279 1 ⟨59,81,23,23,8,15,441⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device45_count upper2901ProjectionD11Device45_rank upper2901ProjectionD11Device45_left upper2901ProjectionD11Device45_right (by decide +kernel)

def upper2901ProjectionD11Device46 : Device := ⟨⟨36,49,14,14,5,1,88⟩, 139, 0⟩
private theorem upper2901ProjectionD11Device46_count : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem upper2901ProjectionD11Device46_rank_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem upper2901ProjectionD11Device46_rank : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device46_rank_0
private def cML_upper2901ProjectionD11Device46_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_upper2901ProjectionD11Device46_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem cMF_upper2901ProjectionD11Device46_right : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_upper2901ProjectionD11Device46_right : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device46_right : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_upper2901ProjectionD11Device46_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device46_right : buildRInf 1 60 200 1 = rIL_upper2901ProjectionD11Device46_right := by decide +kernel
private theorem upper2901ProjectionD11Device46_right_0 : pluckerChunk 49 14 14 5 63 1 7 cML_upper2901ProjectionD11Device46_right rIL_upper2901ProjectionD11Device46_right 60 26 51 0 0 = (38402, 225891) := by decide +kernel
private theorem upper2901ProjectionD11Device46_right_1 : pluckerChunk 49 14 14 5 63 1 7 cML_upper2901ProjectionD11Device46_right rIL_upper2901ProjectionD11Device46_right 60 26 25 38402 225891 = (64963, 828344) := by decide +kernel
private theorem upper2901ProjectionD11Device46_right_2 : pluckerChunk 49 14 14 5 63 1 7 cML_upper2901ProjectionD11Device46_right rIL_upper2901ProjectionD11Device46_right 60 25 0 64963 828344 = (65757, 861247) := by decide +kernel
private theorem upper2901ProjectionD11Device46_right : pluckerUGFast 49 14 14 5 63 1 = (65757, 861247) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device46_right root_upper2901ProjectionD11Device46_right cm_upper2901ProjectionD11Device46_right rl_upper2901ProjectionD11Device46_right
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device46_right_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device46_right_1]
  exact upper2901ProjectionD11Device46_right_2
private def cML_upper2901ProjectionD11Device46_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_upper2901ProjectionD11Device46_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_upper2901ProjectionD11Device46_left : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_upper2901ProjectionD11Device46_left : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device46_left : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_upper2901ProjectionD11Device46_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device46_left : buildRInf 0 60 200 1 = rIL_upper2901ProjectionD11Device46_left := by decide +kernel
private theorem upper2901ProjectionD11Device46_left_0 : pluckerChunk 49 14 14 5 63 0 7 cML_upper2901ProjectionD11Device46_left rIL_upper2901ProjectionD11Device46_left 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem upper2901ProjectionD11Device46_left_1 : pluckerChunk 49 14 14 5 63 0 7 cML_upper2901ProjectionD11Device46_left rIL_upper2901ProjectionD11Device46_left 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem upper2901ProjectionD11Device46_left_2 : pluckerChunk 49 14 14 5 63 0 7 cML_upper2901ProjectionD11Device46_left rIL_upper2901ProjectionD11Device46_left 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem upper2901ProjectionD11Device46_left : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device46_left root_upper2901ProjectionD11Device46_left cm_upper2901ProjectionD11Device46_left rl_upper2901ProjectionD11Device46_left
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device46_left_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device46_left_1]
  exact upper2901ProjectionD11Device46_left_2
theorem upper2901ProjectionD11Device46_ok : proved 2901 3100 upper2901ProjectionD11Device46 := by
  change skewCheck 2901 3100 139 0 ⟨36,49,14,14,5,1,88⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device46_count upper2901ProjectionD11Device46_rank upper2901ProjectionD11Device46_left upper2901ProjectionD11Device46_right (by decide +kernel)

def upper2901ProjectionD11Device47 : Device := ⟨⟨52,71,21,21,8,9,152⟩, 139, 0⟩
private theorem upper2901ProjectionD11Device47_count : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem upper2901ProjectionD11Device47_rank_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem upper2901ProjectionD11Device47_rank_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
private theorem upper2901ProjectionD11Device47_rank : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device47_rank_0]
  exact upper2901ProjectionD11Device47_rank_1
private def cML_upper2901ProjectionD11Device47_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_upper2901ProjectionD11Device47_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121]
private theorem cMF_upper2901ProjectionD11Device47_right : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_upper2901ProjectionD11Device47_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device47_right : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_upper2901ProjectionD11Device47_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device47_right : buildRInf 9 126 200 1 = rIL_upper2901ProjectionD11Device47_right := by decide +kernel
private theorem upper2901ProjectionD11Device47_right_0 : pluckerChunk 71 21 21 8 92 9 11 cML_upper2901ProjectionD11Device47_right rIL_upper2901ProjectionD11Device47_right 126 26 87 0 0 = (79624, 1000668) := by decide +kernel
private theorem upper2901ProjectionD11Device47_right_1 : pluckerChunk 71 21 21 8 92 9 11 cML_upper2901ProjectionD11Device47_right rIL_upper2901ProjectionD11Device47_right 126 26 61 79624 1000668 = (183442, 3932077) := by decide +kernel
private theorem upper2901ProjectionD11Device47_right_2 : pluckerChunk 71 21 21 8 92 9 11 cML_upper2901ProjectionD11Device47_right rIL_upper2901ProjectionD11Device47_right 126 26 35 183442 3932077 = (206060, 5063397) := by decide +kernel
private theorem upper2901ProjectionD11Device47_right_3 : pluckerChunk 71 21 21 8 92 9 11 cML_upper2901ProjectionD11Device47_right rIL_upper2901ProjectionD11Device47_right 126 26 9 206060 5063397 = (206060, 5063397) := by decide +kernel
private theorem upper2901ProjectionD11Device47_right_4 : pluckerChunk 71 21 21 8 92 9 11 cML_upper2901ProjectionD11Device47_right rIL_upper2901ProjectionD11Device47_right 126 9 0 206060 5063397 = (206060, 5063397) := by decide +kernel
private theorem upper2901ProjectionD11Device47_right : pluckerUGFast 71 21 21 8 92 9 = (206060, 5063397) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device47_right root_upper2901ProjectionD11Device47_right cm_upper2901ProjectionD11Device47_right rl_upper2901ProjectionD11Device47_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device47_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device47_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device47_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device47_right_3]
  exact upper2901ProjectionD11Device47_right_4
private def cML_upper2901ProjectionD11Device47_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_upper2901ProjectionD11Device47_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_upper2901ProjectionD11Device47_left : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_upper2901ProjectionD11Device47_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device47_left : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_upper2901ProjectionD11Device47_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device47_left : buildRInf 0 126 200 1 = rIL_upper2901ProjectionD11Device47_left := by decide +kernel
private theorem upper2901ProjectionD11Device47_left_0 : pluckerChunk 71 21 21 8 92 0 11 cML_upper2901ProjectionD11Device47_left rIL_upper2901ProjectionD11Device47_left 126 26 87 0 0 = (94516, 294947) := by decide +kernel
private theorem upper2901ProjectionD11Device47_left_1 : pluckerChunk 71 21 21 8 92 0 11 cML_upper2901ProjectionD11Device47_left rIL_upper2901ProjectionD11Device47_left 126 26 61 94516 294947 = (243598, 2520412) := by decide +kernel
private theorem upper2901ProjectionD11Device47_left_2 : pluckerChunk 71 21 21 8 92 0 11 cML_upper2901ProjectionD11Device47_left rIL_upper2901ProjectionD11Device47_left 126 26 35 243598 2520412 = (309172, 5050697) := by decide +kernel
private theorem upper2901ProjectionD11Device47_left_3 : pluckerChunk 71 21 21 8 92 0 11 cML_upper2901ProjectionD11Device47_left rIL_upper2901ProjectionD11Device47_left 126 26 9 309172 5050697 = (313918, 5326452) := by decide +kernel
private theorem upper2901ProjectionD11Device47_left_4 : pluckerChunk 71 21 21 8 92 0 11 cML_upper2901ProjectionD11Device47_left rIL_upper2901ProjectionD11Device47_left 126 9 0 313918 5326452 = (313918, 5326452) := by decide +kernel
private theorem upper2901ProjectionD11Device47_left : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device47_left root_upper2901ProjectionD11Device47_left cm_upper2901ProjectionD11Device47_left rl_upper2901ProjectionD11Device47_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device47_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device47_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device47_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device47_left_3]
  exact upper2901ProjectionD11Device47_left_4
theorem upper2901ProjectionD11Device47_ok : proved 2901 3100 upper2901ProjectionD11Device47 := by
  change skewCheck 2901 3100 139 0 ⟨52,71,21,21,8,9,152⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device47_count upper2901ProjectionD11Device47_rank upper2901ProjectionD11Device47_left upper2901ProjectionD11Device47_right (by decide +kernel)

def upper2901ProjectionD11Device48 : Device := ⟨⟨40,55,16,16,6,5,368⟩, 139, 0⟩
private theorem upper2901ProjectionD11Device48_count : triStatsFast 55 16 16 6 = (3696, 115885, 36890) := by decide +kernel
private theorem upper2901ProjectionD11Device48_rank_0 : triRankChunk 40 16 16 6 56 0 0 = 43771 := by decide +kernel
private theorem upper2901ProjectionD11Device48_rank : triRankFastB 40 55 16 16 6 = 43771 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device48_rank_0
private def cML_upper2901ProjectionD11Device48_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_upper2901ProjectionD11Device48_right : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem cMF_upper2901ProjectionD11Device48_right : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem root_upper2901ProjectionD11Device48_right : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device48_right : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_upper2901ProjectionD11Device48_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device48_right : buildRInf 5 77 200 1 = rIL_upper2901ProjectionD11Device48_right := by decide +kernel
private theorem upper2901ProjectionD11Device48_right_0 : pluckerChunk 55 16 16 6 71 5 8 cML_upper2901ProjectionD11Device48_right rIL_upper2901ProjectionD11Device48_right 77 26 61 0 0 = (46840, 464786) := by decide +kernel
private theorem upper2901ProjectionD11Device48_right_1 : pluckerChunk 55 16 16 6 71 5 8 cML_upper2901ProjectionD11Device48_right rIL_upper2901ProjectionD11Device48_right 77 26 35 46840 464786 = (82890, 1440044) := by decide +kernel
private theorem upper2901ProjectionD11Device48_right_2 : pluckerChunk 55 16 16 6 71 5 8 cML_upper2901ProjectionD11Device48_right rIL_upper2901ProjectionD11Device48_right 77 26 9 82890 1440044 = (84120, 1497042) := by decide +kernel
private theorem upper2901ProjectionD11Device48_right_3 : pluckerChunk 55 16 16 6 71 5 8 cML_upper2901ProjectionD11Device48_right rIL_upper2901ProjectionD11Device48_right 77 9 0 84120 1497042 = (84120, 1497042) := by decide +kernel
private theorem upper2901ProjectionD11Device48_right : pluckerUGFast 55 16 16 6 71 5 = (84120, 1497042) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device48_right root_upper2901ProjectionD11Device48_right cm_upper2901ProjectionD11Device48_right rl_upper2901ProjectionD11Device48_right
  rw [show 16 + 71 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device48_right_0]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device48_right_1]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device48_right_2]
  exact upper2901ProjectionD11Device48_right_3
private def cML_upper2901ProjectionD11Device48_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_upper2901ProjectionD11Device48_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_upper2901ProjectionD11Device48_left : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem root_upper2901ProjectionD11Device48_left : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device48_left : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_upper2901ProjectionD11Device48_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device48_left : buildRInf 0 77 200 1 = rIL_upper2901ProjectionD11Device48_left := by decide +kernel
private theorem upper2901ProjectionD11Device48_left_0 : pluckerChunk 55 16 16 6 71 0 8 cML_upper2901ProjectionD11Device48_left rIL_upper2901ProjectionD11Device48_left 77 26 61 0 0 = (54362, 212155) := by decide +kernel
private theorem upper2901ProjectionD11Device48_left_1 : pluckerChunk 55 16 16 6 71 0 8 cML_upper2901ProjectionD11Device48_left rIL_upper2901ProjectionD11Device48_left 77 26 35 54362 212155 = (107837, 1235982) := by decide +kernel
private theorem upper2901ProjectionD11Device48_left_2 : pluckerChunk 55 16 16 6 71 0 8 cML_upper2901ProjectionD11Device48_left rIL_upper2901ProjectionD11Device48_left 77 26 9 107837 1235982 = (115747, 1547490) := by decide +kernel
private theorem upper2901ProjectionD11Device48_left_3 : pluckerChunk 55 16 16 6 71 0 8 cML_upper2901ProjectionD11Device48_left rIL_upper2901ProjectionD11Device48_left 77 9 0 115747 1547490 = (115747, 1547490) := by decide +kernel
private theorem upper2901ProjectionD11Device48_left : pluckerUGFast 55 16 16 6 71 0 = (115747, 1547490) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device48_left root_upper2901ProjectionD11Device48_left cm_upper2901ProjectionD11Device48_left rl_upper2901ProjectionD11Device48_left
  rw [show 16 + 71 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device48_left_0]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device48_left_1]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device48_left_2]
  exact upper2901ProjectionD11Device48_left_3
theorem upper2901ProjectionD11Device48_ok : proved 2901 3100 upper2901ProjectionD11Device48 := by
  change skewCheck 2901 3100 139 0 ⟨40,55,16,16,6,5,368⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device48_count upper2901ProjectionD11Device48_rank upper2901ProjectionD11Device48_left upper2901ProjectionD11Device48_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper2901ProjectionD11Device49 : Device := ⟨⟨63,86,25,25,10,17,150⟩, 233, 0⟩
private theorem upper2901ProjectionD11Device49_count : triStatsFast 86 25 25 10 = (13112, 643016, 207570) := by decide +kernel
private theorem upper2901ProjectionD11Device49_rank_0 : triRankChunk 63 25 25 10 70 17 0 = 198255 := by decide +kernel
private theorem upper2901ProjectionD11Device49_rank_1 : triRankChunk 63 25 25 10 17 0 198255 = 244925 := by decide +kernel
private theorem upper2901ProjectionD11Device49_rank : triRankFastB 63 86 25 25 10 = 244925 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device49_rank_0]
  exact upper2901ProjectionD11Device49_rank_1
private def cML_upper2901ProjectionD11Device49_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_upper2901ProjectionD11Device49_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_upper2901ProjectionD11Device49_right : cFastB 25 25 10 111 25 25 = 176 := by decide +kernel
private theorem root_upper2901ProjectionD11Device49_right : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device49_right : buildCMid 25 25 10 111 (nmin (86 + 1) 25) 0 = cML_upper2901ProjectionD11Device49_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device49_right : buildRInf 17 176 200 1 = rIL_upper2901ProjectionD11Device49_right := by decide +kernel
private theorem upper2901ProjectionD11Device49_right_0 : pluckerChunk 86 25 25 10 111 17 13 cML_upper2901ProjectionD11Device49_right rIL_upper2901ProjectionD11Device49_right 176 26 110 0 0 = (99267, 1975972) := by decide +kernel
private theorem upper2901ProjectionD11Device49_right_1 : pluckerChunk 86 25 25 10 111 17 13 cML_upper2901ProjectionD11Device49_right rIL_upper2901ProjectionD11Device49_right 176 26 84 99267 1975972 = (283247, 8068878) := by decide +kernel
private theorem upper2901ProjectionD11Device49_right_2 : pluckerChunk 86 25 25 10 111 17 13 cML_upper2901ProjectionD11Device49_right rIL_upper2901ProjectionD11Device49_right 176 26 58 283247 8068878 = (348657, 11799208) := by decide +kernel
private theorem upper2901ProjectionD11Device49_right_3 : pluckerChunk 86 25 25 10 111 17 13 cML_upper2901ProjectionD11Device49_right rIL_upper2901ProjectionD11Device49_right 176 26 32 348657 11799208 = (349515, 11866227) := by decide +kernel
private theorem upper2901ProjectionD11Device49_right_4 : pluckerChunk 86 25 25 10 111 17 13 cML_upper2901ProjectionD11Device49_right rIL_upper2901ProjectionD11Device49_right 176 26 6 349515 11866227 = (349515, 11866227) := by decide +kernel
private theorem upper2901ProjectionD11Device49_right_5 : pluckerChunk 86 25 25 10 111 17 13 cML_upper2901ProjectionD11Device49_right rIL_upper2901ProjectionD11Device49_right 176 6 0 349515 11866227 = (349515, 11866227) := by decide +kernel
private theorem upper2901ProjectionD11Device49_right : pluckerUGFast 86 25 25 10 111 17 = (349515, 11866227) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device49_right root_upper2901ProjectionD11Device49_right cm_upper2901ProjectionD11Device49_right rl_upper2901ProjectionD11Device49_right
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device49_right_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device49_right_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device49_right_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device49_right_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device49_right_4]
  exact upper2901ProjectionD11Device49_right_5
private def cML_upper2901ProjectionD11Device49_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_upper2901ProjectionD11Device49_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169]
private theorem cMF_upper2901ProjectionD11Device49_left : cFastB 25 25 10 111 25 25 = 176 := by decide +kernel
private theorem root_upper2901ProjectionD11Device49_left : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device49_left : buildCMid 25 25 10 111 (nmin (86 + 1) 25) 0 = cML_upper2901ProjectionD11Device49_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device49_left : buildRInf 0 176 200 1 = rIL_upper2901ProjectionD11Device49_left := by decide +kernel
private theorem upper2901ProjectionD11Device49_left_0 : pluckerChunk 86 25 25 10 111 0 13 cML_upper2901ProjectionD11Device49_left rIL_upper2901ProjectionD11Device49_left 176 26 110 0 0 = (128477, 369017) := by decide +kernel
private theorem upper2901ProjectionD11Device49_left_1 : pluckerChunk 86 25 25 10 111 0 13 cML_upper2901ProjectionD11Device49_left rIL_upper2901ProjectionD11Device49_left 176 26 84 128477 369017 = (412804, 3729720) := by decide +kernel
private theorem upper2901ProjectionD11Device49_left_2 : pluckerChunk 86 25 25 10 111 0 13 cML_upper2901ProjectionD11Device49_left rIL_upper2901ProjectionD11Device49_left 176 26 58 412804 3729720 = (585366, 9802462) := by decide +kernel
private theorem upper2901ProjectionD11Device49_left_3 : pluckerChunk 86 25 25 10 111 0 13 cML_upper2901ProjectionD11Device49_left rIL_upper2901ProjectionD11Device49_left 176 26 32 585366 9802462 = (641637, 13088972) := by decide +kernel
private theorem upper2901ProjectionD11Device49_left_4 : pluckerChunk 86 25 25 10 111 0 13 cML_upper2901ProjectionD11Device49_left rIL_upper2901ProjectionD11Device49_left 176 26 6 641637 13088972 = (642515, 13157639) := by decide +kernel
private theorem upper2901ProjectionD11Device49_left_5 : pluckerChunk 86 25 25 10 111 0 13 cML_upper2901ProjectionD11Device49_left rIL_upper2901ProjectionD11Device49_left 176 6 0 642515 13157639 = (642515, 13157639) := by decide +kernel
private theorem upper2901ProjectionD11Device49_left : pluckerUGFast 86 25 25 10 111 0 = (642515, 13157639) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device49_left root_upper2901ProjectionD11Device49_left cm_upper2901ProjectionD11Device49_left rl_upper2901ProjectionD11Device49_left
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device49_left_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device49_left_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device49_left_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device49_left_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device49_left_4]
  exact upper2901ProjectionD11Device49_left_5
theorem upper2901ProjectionD11Device49_ok : proved 2901 3100 upper2901ProjectionD11Device49 := by
  change skewCheck 2901 3100 233 0 ⟨63,86,25,25,10,17,150⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device49_count upper2901ProjectionD11Device49_rank upper2901ProjectionD11Device49_left upper2901ProjectionD11Device49_right (by decide +kernel)

def upper2901ProjectionD11Device50 : Device := ⟨⟨106,144,46,46,20,30,117⟩, 211, 0⟩
private theorem upper2901ProjectionD11Device50_count : triStatsFast 144 46 46 20 = (69174, 5748435, 2039674) := by decide +kernel
private theorem upper2901ProjectionD11Device50_rank_0 : triRankChunk 106 46 46 20 70 75 0 = 415908 := by decide +kernel
private theorem upper2901ProjectionD11Device50_rank_1 : triRankChunk 106 46 46 20 70 5 415908 = 2136232 := by decide +kernel
private theorem upper2901ProjectionD11Device50_rank_2 : triRankChunk 106 46 46 20 5 0 2136232 = 2139837 := by decide +kernel
private theorem upper2901ProjectionD11Device50_rank : triRankFastB 106 144 46 46 20 = 2139837 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 70 + 75 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device50_rank_0]
  rw [show 75 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device50_rank_1]
  exact upper2901ProjectionD11Device50_rank_2
private def cML_upper2901ProjectionD11Device50_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_upper2901ProjectionD11Device50_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem cMF_upper2901ProjectionD11Device50_right : cFastB 46 46 20 190 46 46 = 567 := by decide +kernel
private theorem root_upper2901ProjectionD11Device50_right : Nat.sqrt 567 = 23 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device50_right : buildCMid 46 46 20 190 (nmin (144 + 1) 46) 0 = cML_upper2901ProjectionD11Device50_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device50_right : buildRInf 30 567 200 1 = rIL_upper2901ProjectionD11Device50_right := by decide +kernel
private theorem upper2901ProjectionD11Device50_right_0 : pluckerChunk 144 46 46 20 190 30 23 cML_upper2901ProjectionD11Device50_right rIL_upper2901ProjectionD11Device50_right 567 26 210 0 0 = (177863, 5841205) := by decide +kernel
private theorem upper2901ProjectionD11Device50_right_1 : pluckerChunk 144 46 46 20 190 30 23 cML_upper2901ProjectionD11Device50_right rIL_upper2901ProjectionD11Device50_right 567 26 184 177863 5841205 = (1118654, 39912344) := by decide +kernel
private theorem upper2901ProjectionD11Device50_right_2 : pluckerChunk 144 46 46 20 190 30 23 cML_upper2901ProjectionD11Device50_right rIL_upper2901ProjectionD11Device50_right 567 26 158 1118654 39912344 = (2111191, 93753313) := by decide +kernel
private theorem upper2901ProjectionD11Device50_right_3 : pluckerChunk 144 46 46 20 190 30 23 cML_upper2901ProjectionD11Device50_right rIL_upper2901ProjectionD11Device50_right 567 26 132 2111191 93753313 = (2720436, 142478990) := by decide +kernel
private theorem upper2901ProjectionD11Device50_right_4 : pluckerChunk 144 46 46 20 190 30 23 cML_upper2901ProjectionD11Device50_right rIL_upper2901ProjectionD11Device50_right 567 26 106 2720436 142478990 = (2950485, 166605871) := by decide +kernel
private theorem upper2901ProjectionD11Device50_right_5 : pluckerChunk 144 46 46 20 190 30 23 cML_upper2901ProjectionD11Device50_right rIL_upper2901ProjectionD11Device50_right 567 26 80 2950485 166605871 = (2959815, 167801326) := by decide +kernel
private theorem upper2901ProjectionD11Device50_right_6 : pluckerChunk 144 46 46 20 190 30 23 cML_upper2901ProjectionD11Device50_right rIL_upper2901ProjectionD11Device50_right 567 26 54 2959815 167801326 = (2959815, 167801326) := by decide +kernel
private theorem upper2901ProjectionD11Device50_right_7 : pluckerChunk 144 46 46 20 190 30 23 cML_upper2901ProjectionD11Device50_right rIL_upper2901ProjectionD11Device50_right 567 26 28 2959815 167801326 = (2959815, 167801326) := by decide +kernel
private theorem upper2901ProjectionD11Device50_right_8 : pluckerChunk 144 46 46 20 190 30 23 cML_upper2901ProjectionD11Device50_right rIL_upper2901ProjectionD11Device50_right 567 26 2 2959815 167801326 = (2959815, 167801326) := by decide +kernel
private theorem upper2901ProjectionD11Device50_right_9 : pluckerChunk 144 46 46 20 190 30 23 cML_upper2901ProjectionD11Device50_right rIL_upper2901ProjectionD11Device50_right 567 2 0 2959815 167801326 = (2959815, 167801326) := by decide +kernel
private theorem upper2901ProjectionD11Device50_right : pluckerUGFast 144 46 46 20 190 30 = (2959815, 167801326) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device50_right root_upper2901ProjectionD11Device50_right cm_upper2901ProjectionD11Device50_right rl_upper2901ProjectionD11Device50_right
  rw [show 46 + 190 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device50_right_0]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device50_right_1]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device50_right_2]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device50_right_3]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device50_right_4]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device50_right_5]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device50_right_6]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device50_right_7]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device50_right_8]
  exact upper2901ProjectionD11Device50_right_9
private def cML_upper2901ProjectionD11Device50_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_upper2901ProjectionD11Device50_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552]
private theorem cMF_upper2901ProjectionD11Device50_left : cFastB 46 46 20 190 46 46 = 567 := by decide +kernel
private theorem root_upper2901ProjectionD11Device50_left : Nat.sqrt 567 = 23 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device50_left : buildCMid 46 46 20 190 (nmin (144 + 1) 46) 0 = cML_upper2901ProjectionD11Device50_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device50_left : buildRInf 0 567 200 1 = rIL_upper2901ProjectionD11Device50_left := by decide +kernel
private theorem upper2901ProjectionD11Device50_left_0 : pluckerChunk 144 46 46 20 190 0 23 cML_upper2901ProjectionD11Device50_left rIL_upper2901ProjectionD11Device50_left 567 26 210 0 0 = (229733, 651265) := by decide +kernel
private theorem upper2901ProjectionD11Device50_left_1 : pluckerChunk 144 46 46 20 190 0 23 cML_upper2901ProjectionD11Device50_left rIL_upper2901ProjectionD11Device50_left 567 26 184 229733 651265 = (1493996, 7798183) := by decide +kernel
private theorem upper2901ProjectionD11Device50_left_2 : pluckerChunk 144 46 46 20 190 0 23 cML_upper2901ProjectionD11Device50_left rIL_upper2901ProjectionD11Device50_left 567 26 158 1493996 7798183 = (3057969, 32411781) := by decide +kernel
private theorem upper2901ProjectionD11Device50_left_3 : pluckerChunk 144 46 46 20 190 0 23 cML_upper2901ProjectionD11Device50_left rIL_upper2901ProjectionD11Device50_left 567 26 132 3057969 32411781 = (4291738, 78667900) := by decide +kernel
private theorem upper2901ProjectionD11Device50_left_4 : pluckerChunk 144 46 46 20 190 0 23 cML_upper2901ProjectionD11Device50_left rIL_upper2901ProjectionD11Device50_left 567 26 106 4291738 78667900 = (5143251, 132326531) := by decide +kernel
private theorem upper2901ProjectionD11Device50_left_5 : pluckerChunk 144 46 46 20 190 0 23 cML_upper2901ProjectionD11Device50_left rIL_upper2901ProjectionD11Device50_left 567 26 80 5143251 132326531 = (5612053, 173596444) := by decide +kernel
private theorem upper2901ProjectionD11Device50_left_6 : pluckerChunk 144 46 46 20 190 0 23 cML_upper2901ProjectionD11Device50_left rIL_upper2901ProjectionD11Device50_left 567 26 54 5612053 173596444 = (5744471, 188329537) := by decide +kernel
private theorem upper2901ProjectionD11Device50_left_7 : pluckerChunk 144 46 46 20 190 0 23 cML_upper2901ProjectionD11Device50_left rIL_upper2901ProjectionD11Device50_left 567 26 28 5744471 188329537 = (5746897, 188652840) := by decide +kernel
private theorem upper2901ProjectionD11Device50_left_8 : pluckerChunk 144 46 46 20 190 0 23 cML_upper2901ProjectionD11Device50_left rIL_upper2901ProjectionD11Device50_left 567 26 2 5746897 188652840 = (5746897, 188652840) := by decide +kernel
private theorem upper2901ProjectionD11Device50_left_9 : pluckerChunk 144 46 46 20 190 0 23 cML_upper2901ProjectionD11Device50_left rIL_upper2901ProjectionD11Device50_left 567 2 0 5746897 188652840 = (5746897, 188652840) := by decide +kernel
private theorem upper2901ProjectionD11Device50_left : pluckerUGFast 144 46 46 20 190 0 = (5746897, 188652840) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device50_left root_upper2901ProjectionD11Device50_left cm_upper2901ProjectionD11Device50_left rl_upper2901ProjectionD11Device50_left
  rw [show 46 + 190 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device50_left_0]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device50_left_1]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device50_left_2]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device50_left_3]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device50_left_4]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device50_left_5]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device50_left_6]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device50_left_7]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device50_left_8]
  exact upper2901ProjectionD11Device50_left_9
theorem upper2901ProjectionD11Device50_ok : proved 2901 3100 upper2901ProjectionD11Device50 := by
  change skewCheck 2901 3100 211 0 ⟨106,144,46,46,20,30,117⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device50_count upper2901ProjectionD11Device50_rank upper2901ProjectionD11Device50_left upper2901ProjectionD11Device50_right (by decide +kernel)

def upper2901ProjectionD11Device51 : Device := ⟨⟨76,104,32,32,13,15,78⟩, 459, 1⟩
private theorem upper2901ProjectionD11Device51_count : triStatsFast 104 32 32 13 = (24920, 1488270, 506345) := by decide +kernel
private theorem upper2901ProjectionD11Device51_rank_0 : triRankChunk 76 32 32 13 70 35 0 = 274705 := by decide +kernel
private theorem upper2901ProjectionD11Device51_rank_1 : triRankChunk 76 32 32 13 35 0 274705 = 552955 := by decide +kernel
private theorem upper2901ProjectionD11Device51_rank : triRankFastB 76 104 32 32 13 = 552955 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device51_rank_0]
  exact upper2901ProjectionD11Device51_rank_1
private def cML_upper2901ProjectionD11Device51_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_upper2901ProjectionD11Device51_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265]
private theorem cMF_upper2901ProjectionD11Device51_right : cFastB 32 32 13 136 32 32 = 280 := by decide +kernel
private theorem root_upper2901ProjectionD11Device51_right : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device51_right : buildCMid 32 32 13 136 (nmin (104 + 1) 32) 0 = cML_upper2901ProjectionD11Device51_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device51_right : buildRInf 15 280 200 1 = rIL_upper2901ProjectionD11Device51_right := by decide +kernel
private theorem upper2901ProjectionD11Device51_right_0 : pluckerChunk 104 32 32 13 136 15 16 cML_upper2901ProjectionD11Device51_right rIL_upper2901ProjectionD11Device51_right 280 26 142 0 0 = (134638, 2403260) := by decide +kernel
private theorem upper2901ProjectionD11Device51_right_1 : pluckerChunk 104 32 32 13 136 15 16 cML_upper2901ProjectionD11Device51_right rIL_upper2901ProjectionD11Device51_right 280 26 116 134638 2403260 = (569488, 13954431) := by decide +kernel
private theorem upper2901ProjectionD11Device51_right_2 : pluckerChunk 104 32 32 13 136 15 16 cML_upper2901ProjectionD11Device51_right rIL_upper2901ProjectionD11Device51_right 280 26 90 569488 13954431 = (838198, 27643561) := by decide +kernel
private theorem upper2901ProjectionD11Device51_right_3 : pluckerChunk 104 32 32 13 136 15 16 cML_upper2901ProjectionD11Device51_right rIL_upper2901ProjectionD11Device51_right 280 26 64 838198 27643561 = (920792, 33804255) := by decide +kernel
private theorem upper2901ProjectionD11Device51_right_4 : pluckerChunk 104 32 32 13 136 15 16 cML_upper2901ProjectionD11Device51_right rIL_upper2901ProjectionD11Device51_right 280 26 38 920792 33804255 = (921188, 33842939) := by decide +kernel
private theorem upper2901ProjectionD11Device51_right_5 : pluckerChunk 104 32 32 13 136 15 16 cML_upper2901ProjectionD11Device51_right rIL_upper2901ProjectionD11Device51_right 280 26 12 921188 33842939 = (921188, 33842939) := by decide +kernel
private theorem upper2901ProjectionD11Device51_right_6 : pluckerChunk 104 32 32 13 136 15 16 cML_upper2901ProjectionD11Device51_right rIL_upper2901ProjectionD11Device51_right 280 12 0 921188 33842939 = (921188, 33842939) := by decide +kernel
private theorem upper2901ProjectionD11Device51_right : pluckerUGFast 104 32 32 13 136 15 = (921188, 33842939) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device51_right root_upper2901ProjectionD11Device51_right cm_upper2901ProjectionD11Device51_right rl_upper2901ProjectionD11Device51_right
  rw [show 32 + 136 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device51_right_0]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device51_right_1]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device51_right_2]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device51_right_3]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device51_right_4]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device51_right_5]
  exact upper2901ProjectionD11Device51_right_6
private def cML_upper2901ProjectionD11Device51_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_upper2901ProjectionD11Device51_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem cMF_upper2901ProjectionD11Device51_left : cFastB 32 32 13 136 32 32 = 280 := by decide +kernel
private theorem root_upper2901ProjectionD11Device51_left : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device51_left : buildCMid 32 32 13 136 (nmin (104 + 1) 32) 0 = cML_upper2901ProjectionD11Device51_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device51_left : buildRInf 1 280 200 1 = rIL_upper2901ProjectionD11Device51_left := by decide +kernel
private theorem upper2901ProjectionD11Device51_left_0 : pluckerChunk 104 32 32 13 136 1 16 cML_upper2901ProjectionD11Device51_left rIL_upper2901ProjectionD11Device51_left 280 26 142 0 0 = (158844, 610644) := by decide +kernel
private theorem upper2901ProjectionD11Device51_left_1 : pluckerChunk 104 32 32 13 136 1 16 cML_upper2901ProjectionD11Device51_left rIL_upper2901ProjectionD11Device51_left 280 26 116 158844 610644 = (713742, 6013934) := by decide +kernel
private theorem upper2901ProjectionD11Device51_left_2 : pluckerChunk 104 32 32 13 136 1 16 cML_upper2901ProjectionD11Device51_left rIL_upper2901ProjectionD11Device51_left 280 26 90 713742 6013934 = (1133275, 18737389) := by decide +kernel
private theorem upper2901ProjectionD11Device51_left_3 : pluckerChunk 104 32 32 13 136 1 16 cML_upper2901ProjectionD11Device51_left rIL_upper2901ProjectionD11Device51_left 280 26 64 1133275 18737389 = (1363765, 31508199) := by decide +kernel
private theorem upper2901ProjectionD11Device51_left_4 : pluckerChunk 104 32 32 13 136 1 16 cML_upper2901ProjectionD11Device51_left rIL_upper2901ProjectionD11Device51_left 280 26 38 1363765 31508199 = (1420640, 35936113) := by decide +kernel
private theorem upper2901ProjectionD11Device51_left_5 : pluckerChunk 104 32 32 13 136 1 16 cML_upper2901ProjectionD11Device51_left rIL_upper2901ProjectionD11Device51_left 280 26 12 1420640 35936113 = (1420770, 35949075) := by decide +kernel
private theorem upper2901ProjectionD11Device51_left_6 : pluckerChunk 104 32 32 13 136 1 16 cML_upper2901ProjectionD11Device51_left rIL_upper2901ProjectionD11Device51_left 280 12 0 1420770 35949075 = (1420770, 35949075) := by decide +kernel
private theorem upper2901ProjectionD11Device51_left : pluckerUGFast 104 32 32 13 136 1 = (1420770, 35949075) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device51_left root_upper2901ProjectionD11Device51_left cm_upper2901ProjectionD11Device51_left rl_upper2901ProjectionD11Device51_left
  rw [show 32 + 136 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device51_left_0]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device51_left_1]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device51_left_2]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device51_left_3]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device51_left_4]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device51_left_5]
  exact upper2901ProjectionD11Device51_left_6
theorem upper2901ProjectionD11Device51_ok : proved 2901 3100 upper2901ProjectionD11Device51 := by
  change skewCheck 2901 3100 459 1 ⟨76,104,32,32,13,15,78⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device51_count upper2901ProjectionD11Device51_rank upper2901ProjectionD11Device51_left upper2901ProjectionD11Device51_right (by decide +kernel)

def upper2901ProjectionD11Device52 : Device := ⟨⟨54,74,21,21,8,9,102⟩, 229, 0⟩
private theorem upper2901ProjectionD11Device52_count : triStatsFast 74 21 21 8 = (8127, 341922, 107214) := by decide +kernel
private theorem upper2901ProjectionD11Device52_rank_0 : triRankChunk 54 21 21 8 70 5 0 = 128526 := by decide +kernel
private theorem upper2901ProjectionD11Device52_rank_1 : triRankChunk 54 21 21 8 5 0 128526 = 130311 := by decide +kernel
private theorem upper2901ProjectionD11Device52_rank : triRankFastB 54 74 21 21 8 = 130311 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device52_rank_0]
  exact upper2901ProjectionD11Device52_rank_1
private def cML_upper2901ProjectionD11Device52_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_upper2901ProjectionD11Device52_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121]
private theorem cMF_upper2901ProjectionD11Device52_right : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_upper2901ProjectionD11Device52_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device52_right : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_upper2901ProjectionD11Device52_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device52_right : buildRInf 9 126 200 1 = rIL_upper2901ProjectionD11Device52_right := by decide +kernel
private theorem upper2901ProjectionD11Device52_right_0 : pluckerChunk 74 21 21 8 95 9 11 cML_upper2901ProjectionD11Device52_right rIL_upper2901ProjectionD11Device52_right 126 26 90 0 0 = (84331, 1059939) := by decide +kernel
private theorem upper2901ProjectionD11Device52_right_1 : pluckerChunk 74 21 21 8 95 9 11 cML_upper2901ProjectionD11Device52_right rIL_upper2901ProjectionD11Device52_right 126 26 64 84331 1059939 = (197977, 4284316) := by decide +kernel
private theorem upper2901ProjectionD11Device52_right_2 : pluckerChunk 74 21 21 8 95 9 11 cML_upper2901ProjectionD11Device52_right rIL_upper2901ProjectionD11Device52_right 126 26 38 197977 4284316 = (228227, 5823822) := by decide +kernel
private theorem upper2901ProjectionD11Device52_right_3 : pluckerChunk 74 21 21 8 95 9 11 cML_upper2901ProjectionD11Device52_right rIL_upper2901ProjectionD11Device52_right 126 26 12 228227 5823822 = (228227, 5823822) := by decide +kernel
private theorem upper2901ProjectionD11Device52_right_4 : pluckerChunk 74 21 21 8 95 9 11 cML_upper2901ProjectionD11Device52_right rIL_upper2901ProjectionD11Device52_right 126 12 0 228227 5823822 = (228227, 5823822) := by decide +kernel
private theorem upper2901ProjectionD11Device52_right : pluckerUGFast 74 21 21 8 95 9 = (228227, 5823822) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device52_right root_upper2901ProjectionD11Device52_right cm_upper2901ProjectionD11Device52_right rl_upper2901ProjectionD11Device52_right
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device52_right_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device52_right_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device52_right_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device52_right_3]
  exact upper2901ProjectionD11Device52_right_4
private def cML_upper2901ProjectionD11Device52_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_upper2901ProjectionD11Device52_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_upper2901ProjectionD11Device52_left : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_upper2901ProjectionD11Device52_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device52_left : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_upper2901ProjectionD11Device52_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device52_left : buildRInf 0 126 200 1 = rIL_upper2901ProjectionD11Device52_left := by decide +kernel
private theorem upper2901ProjectionD11Device52_left_0 : pluckerChunk 74 21 21 8 95 0 11 cML_upper2901ProjectionD11Device52_left rIL_upper2901ProjectionD11Device52_left 126 26 90 0 0 = (99223, 309542) := by decide +kernel
private theorem upper2901ProjectionD11Device52_left_1 : pluckerChunk 74 21 21 8 95 0 11 cML_upper2901ProjectionD11Device52_left rIL_upper2901ProjectionD11Device52_left 126 26 64 99223 309542 = (258133, 2692183) := by decide +kernel
private theorem upper2901ProjectionD11Device52_left_2 : pluckerChunk 74 21 21 8 95 0 11 cML_upper2901ProjectionD11Device52_left rIL_upper2901ProjectionD11Device52_left 126 26 38 258133 2692183 = (333466, 5626685) := by decide +kernel
private theorem upper2901ProjectionD11Device52_left_3 : pluckerChunk 74 21 21 8 95 0 11 cML_upper2901ProjectionD11Device52_left rIL_upper2901ProjectionD11Device52_left 126 26 12 333466 5626685 = (341491, 6099219) := by decide +kernel
private theorem upper2901ProjectionD11Device52_left_4 : pluckerChunk 74 21 21 8 95 0 11 cML_upper2901ProjectionD11Device52_left rIL_upper2901ProjectionD11Device52_left 126 12 0 341491 6099219 = (341491, 6099219) := by decide +kernel
private theorem upper2901ProjectionD11Device52_left : pluckerUGFast 74 21 21 8 95 0 = (341491, 6099219) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device52_left root_upper2901ProjectionD11Device52_left cm_upper2901ProjectionD11Device52_left rl_upper2901ProjectionD11Device52_left
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device52_left_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device52_left_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device52_left_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device52_left_3]
  exact upper2901ProjectionD11Device52_left_4
theorem upper2901ProjectionD11Device52_ok : proved 2901 3100 upper2901ProjectionD11Device52 := by
  change skewCheck 2901 3100 229 0 ⟨54,74,21,21,8,9,102⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device52_count upper2901ProjectionD11Device52_rank upper2901ProjectionD11Device52_left upper2901ProjectionD11Device52_right (by decide +kernel)

def upper2901ProjectionD11Device53 : Device := ⟨⟨38,52,15,15,6,1,52⟩, 229, 0⟩
private theorem upper2901ProjectionD11Device53_count : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel
private theorem upper2901ProjectionD11Device53_rank_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
private theorem upper2901ProjectionD11Device53_rank : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device53_rank_0
private def cML_upper2901ProjectionD11Device53_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_upper2901ProjectionD11Device53_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_upper2901ProjectionD11Device53_right : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_upper2901ProjectionD11Device53_right : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device53_right : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_upper2901ProjectionD11Device53_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device53_right : buildRInf 1 70 200 1 = rIL_upper2901ProjectionD11Device53_right := by decide +kernel
private theorem upper2901ProjectionD11Device53_right_0 : pluckerChunk 52 15 15 6 67 1 8 cML_upper2901ProjectionD11Device53_right rIL_upper2901ProjectionD11Device53_right 70 26 56 0 0 = (46278, 253471) := by decide +kernel
private theorem upper2901ProjectionD11Device53_right_1 : pluckerChunk 52 15 15 6 67 1 8 cML_upper2901ProjectionD11Device53_right rIL_upper2901ProjectionD11Device53_right 70 26 30 46278 253471 = (84133, 1085146) := by decide +kernel
private theorem upper2901ProjectionD11Device53_right_2 : pluckerChunk 52 15 15 6 67 1 8 cML_upper2901ProjectionD11Device53_right rIL_upper2901ProjectionD11Device53_right 70 26 4 84133 1085146 = (86716, 1191345) := by decide +kernel
private theorem upper2901ProjectionD11Device53_right_3 : pluckerChunk 52 15 15 6 67 1 8 cML_upper2901ProjectionD11Device53_right rIL_upper2901ProjectionD11Device53_right 70 4 0 86716 1191345 = (86716, 1191345) := by decide +kernel
private theorem upper2901ProjectionD11Device53_right : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device53_right root_upper2901ProjectionD11Device53_right cm_upper2901ProjectionD11Device53_right rl_upper2901ProjectionD11Device53_right
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device53_right_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device53_right_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device53_right_2]
  exact upper2901ProjectionD11Device53_right_3
private def cML_upper2901ProjectionD11Device53_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_upper2901ProjectionD11Device53_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_upper2901ProjectionD11Device53_left : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_upper2901ProjectionD11Device53_left : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device53_left : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_upper2901ProjectionD11Device53_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device53_left : buildRInf 0 70 200 1 = rIL_upper2901ProjectionD11Device53_left := by decide +kernel
private theorem upper2901ProjectionD11Device53_left_0 : pluckerChunk 52 15 15 6 67 0 8 cML_upper2901ProjectionD11Device53_left rIL_upper2901ProjectionD11Device53_left 70 26 56 0 0 = (47930, 196465) := by decide +kernel
private theorem upper2901ProjectionD11Device53_left_1 : pluckerChunk 52 15 15 6 67 0 8 cML_upper2901ProjectionD11Device53_left rIL_upper2901ProjectionD11Device53_left 70 26 30 47930 196465 = (90117, 1032963) := by decide +kernel
private theorem upper2901ProjectionD11Device53_left_2 : pluckerChunk 52 15 15 6 67 0 8 cML_upper2901ProjectionD11Device53_left rIL_upper2901ProjectionD11Device53_left 70 26 4 90117 1032963 = (94281, 1196578) := by decide +kernel
private theorem upper2901ProjectionD11Device53_left_3 : pluckerChunk 52 15 15 6 67 0 8 cML_upper2901ProjectionD11Device53_left rIL_upper2901ProjectionD11Device53_left 70 4 0 94281 1196578 = (94281, 1196578) := by decide +kernel
private theorem upper2901ProjectionD11Device53_left : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device53_left root_upper2901ProjectionD11Device53_left cm_upper2901ProjectionD11Device53_left rl_upper2901ProjectionD11Device53_left
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device53_left_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device53_left_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device53_left_2]
  exact upper2901ProjectionD11Device53_left_3
theorem upper2901ProjectionD11Device53_ok : proved 2901 3100 upper2901ProjectionD11Device53 := by
  change skewCheck 2901 3100 229 0 ⟨38,52,15,15,6,1,52⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device53_count upper2901ProjectionD11Device53_rank upper2901ProjectionD11Device53_left upper2901ProjectionD11Device53_right (by decide +kernel)

def upper2901ProjectionD11Device54 : Device := ⟨⟨33,45,13,13,5,0,52⟩, 229, 0⟩
private theorem upper2901ProjectionD11Device54_count : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel
private theorem upper2901ProjectionD11Device54_rank_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
private theorem upper2901ProjectionD11Device54_rank : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device54_rank_0
private def cML_upper2901ProjectionD11Device54_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_upper2901ProjectionD11Device54_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_upper2901ProjectionD11Device54_right : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_upper2901ProjectionD11Device54_right : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device54_right : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_upper2901ProjectionD11Device54_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device54_right : buildRInf 0 54 200 1 = rIL_upper2901ProjectionD11Device54_right := by decide +kernel
private theorem upper2901ProjectionD11Device54_right_0 : pluckerChunk 45 13 13 5 58 0 7 cML_upper2901ProjectionD11Device54_right rIL_upper2901ProjectionD11Device54_right 54 26 45 0 0 = (33396, 156656) := by decide +kernel
private theorem upper2901ProjectionD11Device54_right_1 : pluckerChunk 45 13 13 5 58 0 7 cML_upper2901ProjectionD11Device54_right rIL_upper2901ProjectionD11Device54_right 54 26 19 33396 156656 = (54302, 592623) := by decide +kernel
private theorem upper2901ProjectionD11Device54_right_2 : pluckerChunk 45 13 13 5 58 0 7 cML_upper2901ProjectionD11Device54_right rIL_upper2901ProjectionD11Device54_right 54 19 0 54302 592623 = (54628, 605457) := by decide +kernel
private theorem upper2901ProjectionD11Device54_right : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device54_right root_upper2901ProjectionD11Device54_right cm_upper2901ProjectionD11Device54_right rl_upper2901ProjectionD11Device54_right
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device54_right_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device54_right_1]
  exact upper2901ProjectionD11Device54_right_2
private def cML_upper2901ProjectionD11Device54_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_upper2901ProjectionD11Device54_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_upper2901ProjectionD11Device54_left : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_upper2901ProjectionD11Device54_left : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device54_left : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_upper2901ProjectionD11Device54_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device54_left : buildRInf 0 54 200 1 = rIL_upper2901ProjectionD11Device54_left := by decide +kernel
private theorem upper2901ProjectionD11Device54_left_0 : pluckerChunk 45 13 13 5 58 0 7 cML_upper2901ProjectionD11Device54_left rIL_upper2901ProjectionD11Device54_left 54 26 45 0 0 = (33396, 156656) := by decide +kernel
private theorem upper2901ProjectionD11Device54_left_1 : pluckerChunk 45 13 13 5 58 0 7 cML_upper2901ProjectionD11Device54_left rIL_upper2901ProjectionD11Device54_left 54 26 19 33396 156656 = (54302, 592623) := by decide +kernel
private theorem upper2901ProjectionD11Device54_left_2 : pluckerChunk 45 13 13 5 58 0 7 cML_upper2901ProjectionD11Device54_left rIL_upper2901ProjectionD11Device54_left 54 19 0 54302 592623 = (54628, 605457) := by decide +kernel
private theorem upper2901ProjectionD11Device54_left : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device54_left root_upper2901ProjectionD11Device54_left cm_upper2901ProjectionD11Device54_left rl_upper2901ProjectionD11Device54_left
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device54_left_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device54_left_1]
  exact upper2901ProjectionD11Device54_left_2
theorem upper2901ProjectionD11Device54_ok : proved 2901 3100 upper2901ProjectionD11Device54 := by
  change skewCheck 2901 3100 229 0 ⟨33,45,13,13,5,0,52⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device54_count upper2901ProjectionD11Device54_rank upper2901ProjectionD11Device54_left upper2901ProjectionD11Device54_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper2901ProjectionD11Device55 : Device := ⟨⟨29,40,11,11,4,0,123⟩, 229, 0⟩
private theorem upper2901ProjectionD11Device55_count : triStatsFast 40 11 11 4 = (1420, 32160, 9650) := by decide +kernel
private theorem upper2901ProjectionD11Device55_rank_0 : triRankChunk 29 11 11 4 41 0 0 = 12350 := by decide +kernel
private theorem upper2901ProjectionD11Device55_rank : triRankFastB 29 40 11 11 4 = 12350 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device55_rank_0
private def cML_upper2901ProjectionD11Device55_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_upper2901ProjectionD11Device55_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_upper2901ProjectionD11Device55_right : cFastB 11 11 4 51 11 11 = 40 := by decide +kernel
private theorem root_upper2901ProjectionD11Device55_right : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device55_right : buildCMid 11 11 4 51 (nmin (40 + 1) 11) 0 = cML_upper2901ProjectionD11Device55_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device55_right : buildRInf 0 40 200 1 = rIL_upper2901ProjectionD11Device55_right := by decide +kernel
private theorem upper2901ProjectionD11Device55_right_0 : pluckerChunk 40 11 11 4 51 0 6 cML_upper2901ProjectionD11Device55_right rIL_upper2901ProjectionD11Device55_right 40 26 36 0 0 = (22731, 122803) := by decide +kernel
private theorem upper2901ProjectionD11Device55_right_1 : pluckerChunk 40 11 11 4 51 0 6 cML_upper2901ProjectionD11Device55_right rIL_upper2901ProjectionD11Device55_right 40 26 10 22731 122803 = (32126, 323562) := by decide +kernel
private theorem upper2901ProjectionD11Device55_right_2 : pluckerChunk 40 11 11 4 51 0 6 cML_upper2901ProjectionD11Device55_right rIL_upper2901ProjectionD11Device55_right 40 10 0 32126 323562 = (32126, 323562) := by decide +kernel
private theorem upper2901ProjectionD11Device55_right : pluckerUGFast 40 11 11 4 51 0 = (32126, 323562) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device55_right root_upper2901ProjectionD11Device55_right cm_upper2901ProjectionD11Device55_right rl_upper2901ProjectionD11Device55_right
  rw [show 11 + 51 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device55_right_0]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device55_right_1]
  exact upper2901ProjectionD11Device55_right_2
private def cML_upper2901ProjectionD11Device55_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_upper2901ProjectionD11Device55_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_upper2901ProjectionD11Device55_left : cFastB 11 11 4 51 11 11 = 40 := by decide +kernel
private theorem root_upper2901ProjectionD11Device55_left : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device55_left : buildCMid 11 11 4 51 (nmin (40 + 1) 11) 0 = cML_upper2901ProjectionD11Device55_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device55_left : buildRInf 0 40 200 1 = rIL_upper2901ProjectionD11Device55_left := by decide +kernel
private theorem upper2901ProjectionD11Device55_left_0 : pluckerChunk 40 11 11 4 51 0 6 cML_upper2901ProjectionD11Device55_left rIL_upper2901ProjectionD11Device55_left 40 26 36 0 0 = (22731, 122803) := by decide +kernel
private theorem upper2901ProjectionD11Device55_left_1 : pluckerChunk 40 11 11 4 51 0 6 cML_upper2901ProjectionD11Device55_left rIL_upper2901ProjectionD11Device55_left 40 26 10 22731 122803 = (32126, 323562) := by decide +kernel
private theorem upper2901ProjectionD11Device55_left_2 : pluckerChunk 40 11 11 4 51 0 6 cML_upper2901ProjectionD11Device55_left rIL_upper2901ProjectionD11Device55_left 40 10 0 32126 323562 = (32126, 323562) := by decide +kernel
private theorem upper2901ProjectionD11Device55_left : pluckerUGFast 40 11 11 4 51 0 = (32126, 323562) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device55_left root_upper2901ProjectionD11Device55_left cm_upper2901ProjectionD11Device55_left rl_upper2901ProjectionD11Device55_left
  rw [show 11 + 51 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device55_left_0]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device55_left_1]
  exact upper2901ProjectionD11Device55_left_2
theorem upper2901ProjectionD11Device55_ok : proved 2901 3100 upper2901ProjectionD11Device55 := by
  change skewCheck 2901 3100 229 0 ⟨29,40,11,11,4,0,123⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device55_count upper2901ProjectionD11Device55_rank upper2901ProjectionD11Device55_left upper2901ProjectionD11Device55_right (by decide +kernel)

def upper2901ProjectionD11Device56 : Device := ⟨⟨54,74,21,21,8,14,279⟩, 229, 0⟩
private theorem upper2901ProjectionD11Device56_count : triStatsFast 74 21 21 8 = (8127, 341922, 107214) := by decide +kernel
private theorem upper2901ProjectionD11Device56_rank_0 : triRankChunk 54 21 21 8 70 5 0 = 128526 := by decide +kernel
private theorem upper2901ProjectionD11Device56_rank_1 : triRankChunk 54 21 21 8 5 0 128526 = 130311 := by decide +kernel
private theorem upper2901ProjectionD11Device56_rank : triRankFastB 54 74 21 21 8 = 130311 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device56_rank_0]
  exact upper2901ProjectionD11Device56_rank_1
private def cML_upper2901ProjectionD11Device56_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_upper2901ProjectionD11Device56_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem cMF_upper2901ProjectionD11Device56_right : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_upper2901ProjectionD11Device56_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device56_right : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_upper2901ProjectionD11Device56_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device56_right : buildRInf 14 126 200 1 = rIL_upper2901ProjectionD11Device56_right := by decide +kernel
private theorem upper2901ProjectionD11Device56_right_0 : pluckerChunk 74 21 21 8 95 14 11 cML_upper2901ProjectionD11Device56_right rIL_upper2901ProjectionD11Device56_right 126 26 90 0 0 = (76453, 1344513) := by decide +kernel
private theorem upper2901ProjectionD11Device56_right_1 : pluckerChunk 74 21 21 8 95 14 11 cML_upper2901ProjectionD11Device56_right rIL_upper2901ProjectionD11Device56_right 126 26 64 76453 1344513 = (173485, 4566576) := by decide +kernel
private theorem upper2901ProjectionD11Device56_right_2 : pluckerChunk 74 21 21 8 95 14 11 cML_upper2901ProjectionD11Device56_right rIL_upper2901ProjectionD11Device56_right 126 26 38 173485 4566576 = (191461, 5546578) := by decide +kernel
private theorem upper2901ProjectionD11Device56_right_3 : pluckerChunk 74 21 21 8 95 14 11 cML_upper2901ProjectionD11Device56_right rIL_upper2901ProjectionD11Device56_right 126 26 12 191461 5546578 = (191461, 5546578) := by decide +kernel
private theorem upper2901ProjectionD11Device56_right_4 : pluckerChunk 74 21 21 8 95 14 11 cML_upper2901ProjectionD11Device56_right rIL_upper2901ProjectionD11Device56_right 126 12 0 191461 5546578 = (191461, 5546578) := by decide +kernel
private theorem upper2901ProjectionD11Device56_right : pluckerUGFast 74 21 21 8 95 14 = (191461, 5546578) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device56_right root_upper2901ProjectionD11Device56_right cm_upper2901ProjectionD11Device56_right rl_upper2901ProjectionD11Device56_right
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device56_right_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device56_right_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device56_right_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device56_right_3]
  exact upper2901ProjectionD11Device56_right_4
private def cML_upper2901ProjectionD11Device56_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_upper2901ProjectionD11Device56_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_upper2901ProjectionD11Device56_left : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_upper2901ProjectionD11Device56_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device56_left : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_upper2901ProjectionD11Device56_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device56_left : buildRInf 0 126 200 1 = rIL_upper2901ProjectionD11Device56_left := by decide +kernel
private theorem upper2901ProjectionD11Device56_left_0 : pluckerChunk 74 21 21 8 95 0 11 cML_upper2901ProjectionD11Device56_left rIL_upper2901ProjectionD11Device56_left 126 26 90 0 0 = (99223, 309542) := by decide +kernel
private theorem upper2901ProjectionD11Device56_left_1 : pluckerChunk 74 21 21 8 95 0 11 cML_upper2901ProjectionD11Device56_left rIL_upper2901ProjectionD11Device56_left 126 26 64 99223 309542 = (258133, 2692183) := by decide +kernel
private theorem upper2901ProjectionD11Device56_left_2 : pluckerChunk 74 21 21 8 95 0 11 cML_upper2901ProjectionD11Device56_left rIL_upper2901ProjectionD11Device56_left 126 26 38 258133 2692183 = (333466, 5626685) := by decide +kernel
private theorem upper2901ProjectionD11Device56_left_3 : pluckerChunk 74 21 21 8 95 0 11 cML_upper2901ProjectionD11Device56_left rIL_upper2901ProjectionD11Device56_left 126 26 12 333466 5626685 = (341491, 6099219) := by decide +kernel
private theorem upper2901ProjectionD11Device56_left_4 : pluckerChunk 74 21 21 8 95 0 11 cML_upper2901ProjectionD11Device56_left rIL_upper2901ProjectionD11Device56_left 126 12 0 341491 6099219 = (341491, 6099219) := by decide +kernel
private theorem upper2901ProjectionD11Device56_left : pluckerUGFast 74 21 21 8 95 0 = (341491, 6099219) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device56_left root_upper2901ProjectionD11Device56_left cm_upper2901ProjectionD11Device56_left rl_upper2901ProjectionD11Device56_left
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device56_left_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device56_left_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device56_left_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device56_left_3]
  exact upper2901ProjectionD11Device56_left_4
theorem upper2901ProjectionD11Device56_ok : proved 2901 3100 upper2901ProjectionD11Device56 := by
  change skewCheck 2901 3100 229 0 ⟨54,74,21,21,8,14,279⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device56_count upper2901ProjectionD11Device56_rank upper2901ProjectionD11Device56_left upper2901ProjectionD11Device56_right (by decide +kernel)

def upper2901ProjectionD11Device57 : Device := ⟨⟨33,45,13,13,5,1,92⟩, 229, 0⟩
private theorem upper2901ProjectionD11Device57_count : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel
private theorem upper2901ProjectionD11Device57_rank_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
private theorem upper2901ProjectionD11Device57_rank : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device57_rank_0
private def cML_upper2901ProjectionD11Device57_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_upper2901ProjectionD11Device57_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem cMF_upper2901ProjectionD11Device57_right : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_upper2901ProjectionD11Device57_right : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device57_right : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_upper2901ProjectionD11Device57_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device57_right : buildRInf 1 54 200 1 = rIL_upper2901ProjectionD11Device57_right := by decide +kernel
private theorem upper2901ProjectionD11Device57_right_0 : pluckerChunk 45 13 13 5 58 1 7 cML_upper2901ProjectionD11Device57_right rIL_upper2901ProjectionD11Device57_right 54 26 45 0 0 = (31878, 196574) := by decide +kernel
private theorem upper2901ProjectionD11Device57_right_1 : pluckerChunk 45 13 13 5 58 1 7 cML_upper2901ProjectionD11Device57_right rIL_upper2901ProjectionD11Device57_right 54 26 19 31878 196574 = (49640, 598663) := by decide +kernel
private theorem upper2901ProjectionD11Device57_right_2 : pluckerChunk 45 13 13 5 58 1 7 cML_upper2901ProjectionD11Device57_right rIL_upper2901ProjectionD11Device57_right 54 19 0 49640 598663 = (49719, 601944) := by decide +kernel
private theorem upper2901ProjectionD11Device57_right : pluckerUGFast 45 13 13 5 58 1 = (49719, 601944) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device57_right root_upper2901ProjectionD11Device57_right cm_upper2901ProjectionD11Device57_right rl_upper2901ProjectionD11Device57_right
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device57_right_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device57_right_1]
  exact upper2901ProjectionD11Device57_right_2
private def cML_upper2901ProjectionD11Device57_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_upper2901ProjectionD11Device57_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_upper2901ProjectionD11Device57_left : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_upper2901ProjectionD11Device57_left : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device57_left : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_upper2901ProjectionD11Device57_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device57_left : buildRInf 0 54 200 1 = rIL_upper2901ProjectionD11Device57_left := by decide +kernel
private theorem upper2901ProjectionD11Device57_left_0 : pluckerChunk 45 13 13 5 58 0 7 cML_upper2901ProjectionD11Device57_left rIL_upper2901ProjectionD11Device57_left 54 26 45 0 0 = (33396, 156656) := by decide +kernel
private theorem upper2901ProjectionD11Device57_left_1 : pluckerChunk 45 13 13 5 58 0 7 cML_upper2901ProjectionD11Device57_left rIL_upper2901ProjectionD11Device57_left 54 26 19 33396 156656 = (54302, 592623) := by decide +kernel
private theorem upper2901ProjectionD11Device57_left_2 : pluckerChunk 45 13 13 5 58 0 7 cML_upper2901ProjectionD11Device57_left rIL_upper2901ProjectionD11Device57_left 54 19 0 54302 592623 = (54628, 605457) := by decide +kernel
private theorem upper2901ProjectionD11Device57_left : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device57_left root_upper2901ProjectionD11Device57_left cm_upper2901ProjectionD11Device57_left rl_upper2901ProjectionD11Device57_left
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device57_left_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device57_left_1]
  exact upper2901ProjectionD11Device57_left_2
theorem upper2901ProjectionD11Device57_ok : proved 2901 3100 upper2901ProjectionD11Device57 := by
  change skewCheck 2901 3100 229 0 ⟨33,45,13,13,5,1,92⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device57_count upper2901ProjectionD11Device57_rank upper2901ProjectionD11Device57_left upper2901ProjectionD11Device57_right (by decide +kernel)

def upper2901ProjectionD11Device58 : Device := ⟨⟨46,63,18,18,7,8,167⟩, 229, 0⟩
private theorem upper2901ProjectionD11Device58_count : triStatsFast 63 18 18 7 = (5280, 189256, 59732) := by decide +kernel
private theorem upper2901ProjectionD11Device58_rank_0 : triRankChunk 46 18 18 7 64 0 0 = 72280 := by decide +kernel
private theorem upper2901ProjectionD11Device58_rank : triRankFastB 46 63 18 18 7 = 72280 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device58_rank_0
private def cML_upper2901ProjectionD11Device58_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_upper2901ProjectionD11Device58_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88]
private theorem cMF_upper2901ProjectionD11Device58_right : cFastB 18 18 7 81 18 18 = 96 := by decide +kernel
private theorem root_upper2901ProjectionD11Device58_right : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device58_right : buildCMid 18 18 7 81 (nmin (63 + 1) 18) 0 = cML_upper2901ProjectionD11Device58_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device58_right : buildRInf 8 96 200 1 = rIL_upper2901ProjectionD11Device58_right := by decide +kernel
private theorem upper2901ProjectionD11Device58_right_0 : pluckerChunk 63 18 18 7 81 8 9 cML_upper2901ProjectionD11Device58_right rIL_upper2901ProjectionD11Device58_right 96 26 73 0 0 = (60239, 745960) := by decide +kernel
private theorem upper2901ProjectionD11Device58_right_1 : pluckerChunk 63 18 18 7 81 8 9 cML_upper2901ProjectionD11Device58_right rIL_upper2901ProjectionD11Device58_right 96 26 47 60239 745960 = (119077, 2466588) := by decide +kernel
private theorem upper2901ProjectionD11Device58_right_2 : pluckerChunk 63 18 18 7 81 8 9 cML_upper2901ProjectionD11Device58_right rIL_upper2901ProjectionD11Device58_right 96 26 21 119077 2466588 = (124793, 2747711) := by decide +kernel
private theorem upper2901ProjectionD11Device58_right_3 : pluckerChunk 63 18 18 7 81 8 9 cML_upper2901ProjectionD11Device58_right rIL_upper2901ProjectionD11Device58_right 96 21 0 124793 2747711 = (124793, 2747711) := by decide +kernel
private theorem upper2901ProjectionD11Device58_right : pluckerUGFast 63 18 18 7 81 8 = (124793, 2747711) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device58_right root_upper2901ProjectionD11Device58_right cm_upper2901ProjectionD11Device58_right rl_upper2901ProjectionD11Device58_right
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device58_right_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device58_right_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device58_right_2]
  exact upper2901ProjectionD11Device58_right_3
private def cML_upper2901ProjectionD11Device58_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_upper2901ProjectionD11Device58_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_upper2901ProjectionD11Device58_left : cFastB 18 18 7 81 18 18 = 96 := by decide +kernel
private theorem root_upper2901ProjectionD11Device58_left : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device58_left : buildCMid 18 18 7 81 (nmin (63 + 1) 18) 0 = cML_upper2901ProjectionD11Device58_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device58_left : buildRInf 0 96 200 1 = rIL_upper2901ProjectionD11Device58_left := by decide +kernel
private theorem upper2901ProjectionD11Device58_left_0 : pluckerChunk 63 18 18 7 81 0 9 cML_upper2901ProjectionD11Device58_left rIL_upper2901ProjectionD11Device58_left 96 26 73 0 0 = (72686, 253975) := by decide +kernel
private theorem upper2901ProjectionD11Device58_left_1 : pluckerChunk 63 18 18 7 81 0 9 cML_upper2901ProjectionD11Device58_left rIL_upper2901ProjectionD11Device58_left 96 26 47 72686 253975 = (162487, 1823533) := by decide +kernel
private theorem upper2901ProjectionD11Device58_left_2 : pluckerChunk 63 18 18 7 81 0 9 cML_upper2901ProjectionD11Device58_left rIL_upper2901ProjectionD11Device58_left 96 26 21 162487 1823533 = (189025, 2884003) := by decide +kernel
private theorem upper2901ProjectionD11Device58_left_3 : pluckerChunk 63 18 18 7 81 0 9 cML_upper2901ProjectionD11Device58_left rIL_upper2901ProjectionD11Device58_left 96 21 0 189025 2884003 = (189097, 2888295) := by decide +kernel
private theorem upper2901ProjectionD11Device58_left : pluckerUGFast 63 18 18 7 81 0 = (189097, 2888295) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device58_left root_upper2901ProjectionD11Device58_left cm_upper2901ProjectionD11Device58_left rl_upper2901ProjectionD11Device58_left
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device58_left_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device58_left_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device58_left_2]
  exact upper2901ProjectionD11Device58_left_3
theorem upper2901ProjectionD11Device58_ok : proved 2901 3100 upper2901ProjectionD11Device58 := by
  change skewCheck 2901 3100 229 0 ⟨46,63,18,18,7,8,167⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device58_count upper2901ProjectionD11Device58_rank upper2901ProjectionD11Device58_left upper2901ProjectionD11Device58_right (by decide +kernel)

def upper2901ProjectionD11Device59 : Device := ⟨⟨40,55,16,16,6,5,178⟩, 229, 0⟩
private theorem upper2901ProjectionD11Device59_count : triStatsFast 55 16 16 6 = (3696, 115885, 36890) := by decide +kernel
private theorem upper2901ProjectionD11Device59_rank_0 : triRankChunk 40 16 16 6 56 0 0 = 43771 := by decide +kernel
private theorem upper2901ProjectionD11Device59_rank : triRankFastB 40 55 16 16 6 = 43771 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device59_rank_0
private def cML_upper2901ProjectionD11Device59_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_upper2901ProjectionD11Device59_right : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem cMF_upper2901ProjectionD11Device59_right : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem root_upper2901ProjectionD11Device59_right : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device59_right : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_upper2901ProjectionD11Device59_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device59_right : buildRInf 5 77 200 1 = rIL_upper2901ProjectionD11Device59_right := by decide +kernel
private theorem upper2901ProjectionD11Device59_right_0 : pluckerChunk 55 16 16 6 71 5 8 cML_upper2901ProjectionD11Device59_right rIL_upper2901ProjectionD11Device59_right 77 26 61 0 0 = (46840, 464786) := by decide +kernel
private theorem upper2901ProjectionD11Device59_right_1 : pluckerChunk 55 16 16 6 71 5 8 cML_upper2901ProjectionD11Device59_right rIL_upper2901ProjectionD11Device59_right 77 26 35 46840 464786 = (82890, 1440044) := by decide +kernel
private theorem upper2901ProjectionD11Device59_right_2 : pluckerChunk 55 16 16 6 71 5 8 cML_upper2901ProjectionD11Device59_right rIL_upper2901ProjectionD11Device59_right 77 26 9 82890 1440044 = (84120, 1497042) := by decide +kernel
private theorem upper2901ProjectionD11Device59_right_3 : pluckerChunk 55 16 16 6 71 5 8 cML_upper2901ProjectionD11Device59_right rIL_upper2901ProjectionD11Device59_right 77 9 0 84120 1497042 = (84120, 1497042) := by decide +kernel
private theorem upper2901ProjectionD11Device59_right : pluckerUGFast 55 16 16 6 71 5 = (84120, 1497042) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device59_right root_upper2901ProjectionD11Device59_right cm_upper2901ProjectionD11Device59_right rl_upper2901ProjectionD11Device59_right
  rw [show 16 + 71 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device59_right_0]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device59_right_1]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device59_right_2]
  exact upper2901ProjectionD11Device59_right_3
private def cML_upper2901ProjectionD11Device59_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_upper2901ProjectionD11Device59_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_upper2901ProjectionD11Device59_left : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem root_upper2901ProjectionD11Device59_left : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device59_left : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_upper2901ProjectionD11Device59_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device59_left : buildRInf 0 77 200 1 = rIL_upper2901ProjectionD11Device59_left := by decide +kernel
private theorem upper2901ProjectionD11Device59_left_0 : pluckerChunk 55 16 16 6 71 0 8 cML_upper2901ProjectionD11Device59_left rIL_upper2901ProjectionD11Device59_left 77 26 61 0 0 = (54362, 212155) := by decide +kernel
private theorem upper2901ProjectionD11Device59_left_1 : pluckerChunk 55 16 16 6 71 0 8 cML_upper2901ProjectionD11Device59_left rIL_upper2901ProjectionD11Device59_left 77 26 35 54362 212155 = (107837, 1235982) := by decide +kernel
private theorem upper2901ProjectionD11Device59_left_2 : pluckerChunk 55 16 16 6 71 0 8 cML_upper2901ProjectionD11Device59_left rIL_upper2901ProjectionD11Device59_left 77 26 9 107837 1235982 = (115747, 1547490) := by decide +kernel
private theorem upper2901ProjectionD11Device59_left_3 : pluckerChunk 55 16 16 6 71 0 8 cML_upper2901ProjectionD11Device59_left rIL_upper2901ProjectionD11Device59_left 77 9 0 115747 1547490 = (115747, 1547490) := by decide +kernel
private theorem upper2901ProjectionD11Device59_left : pluckerUGFast 55 16 16 6 71 0 = (115747, 1547490) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device59_left root_upper2901ProjectionD11Device59_left cm_upper2901ProjectionD11Device59_left rl_upper2901ProjectionD11Device59_left
  rw [show 16 + 71 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device59_left_0]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device59_left_1]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device59_left_2]
  exact upper2901ProjectionD11Device59_left_3
theorem upper2901ProjectionD11Device59_ok : proved 2901 3100 upper2901ProjectionD11Device59 := by
  change skewCheck 2901 3100 229 0 ⟨40,55,16,16,6,5,178⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device59_count upper2901ProjectionD11Device59_rank upper2901ProjectionD11Device59_left upper2901ProjectionD11Device59_right (by decide +kernel)

def upper2901ProjectionD11Device60 : Device := ⟨⟨54,74,21,21,8,14,203⟩, 319, 0⟩
private theorem upper2901ProjectionD11Device60_count : triStatsFast 74 21 21 8 = (8127, 341922, 107214) := by decide +kernel
private theorem upper2901ProjectionD11Device60_rank_0 : triRankChunk 54 21 21 8 70 5 0 = 128526 := by decide +kernel
private theorem upper2901ProjectionD11Device60_rank_1 : triRankChunk 54 21 21 8 5 0 128526 = 130311 := by decide +kernel
private theorem upper2901ProjectionD11Device60_rank : triRankFastB 54 74 21 21 8 = 130311 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device60_rank_0]
  exact upper2901ProjectionD11Device60_rank_1
private def cML_upper2901ProjectionD11Device60_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_upper2901ProjectionD11Device60_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem cMF_upper2901ProjectionD11Device60_right : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_upper2901ProjectionD11Device60_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device60_right : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_upper2901ProjectionD11Device60_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device60_right : buildRInf 14 126 200 1 = rIL_upper2901ProjectionD11Device60_right := by decide +kernel
private theorem upper2901ProjectionD11Device60_right_0 : pluckerChunk 74 21 21 8 95 14 11 cML_upper2901ProjectionD11Device60_right rIL_upper2901ProjectionD11Device60_right 126 26 90 0 0 = (76453, 1344513) := by decide +kernel
private theorem upper2901ProjectionD11Device60_right_1 : pluckerChunk 74 21 21 8 95 14 11 cML_upper2901ProjectionD11Device60_right rIL_upper2901ProjectionD11Device60_right 126 26 64 76453 1344513 = (173485, 4566576) := by decide +kernel
private theorem upper2901ProjectionD11Device60_right_2 : pluckerChunk 74 21 21 8 95 14 11 cML_upper2901ProjectionD11Device60_right rIL_upper2901ProjectionD11Device60_right 126 26 38 173485 4566576 = (191461, 5546578) := by decide +kernel
private theorem upper2901ProjectionD11Device60_right_3 : pluckerChunk 74 21 21 8 95 14 11 cML_upper2901ProjectionD11Device60_right rIL_upper2901ProjectionD11Device60_right 126 26 12 191461 5546578 = (191461, 5546578) := by decide +kernel
private theorem upper2901ProjectionD11Device60_right_4 : pluckerChunk 74 21 21 8 95 14 11 cML_upper2901ProjectionD11Device60_right rIL_upper2901ProjectionD11Device60_right 126 12 0 191461 5546578 = (191461, 5546578) := by decide +kernel
private theorem upper2901ProjectionD11Device60_right : pluckerUGFast 74 21 21 8 95 14 = (191461, 5546578) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device60_right root_upper2901ProjectionD11Device60_right cm_upper2901ProjectionD11Device60_right rl_upper2901ProjectionD11Device60_right
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device60_right_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device60_right_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device60_right_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device60_right_3]
  exact upper2901ProjectionD11Device60_right_4
private def cML_upper2901ProjectionD11Device60_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_upper2901ProjectionD11Device60_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_upper2901ProjectionD11Device60_left : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_upper2901ProjectionD11Device60_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device60_left : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_upper2901ProjectionD11Device60_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device60_left : buildRInf 0 126 200 1 = rIL_upper2901ProjectionD11Device60_left := by decide +kernel
private theorem upper2901ProjectionD11Device60_left_0 : pluckerChunk 74 21 21 8 95 0 11 cML_upper2901ProjectionD11Device60_left rIL_upper2901ProjectionD11Device60_left 126 26 90 0 0 = (99223, 309542) := by decide +kernel
private theorem upper2901ProjectionD11Device60_left_1 : pluckerChunk 74 21 21 8 95 0 11 cML_upper2901ProjectionD11Device60_left rIL_upper2901ProjectionD11Device60_left 126 26 64 99223 309542 = (258133, 2692183) := by decide +kernel
private theorem upper2901ProjectionD11Device60_left_2 : pluckerChunk 74 21 21 8 95 0 11 cML_upper2901ProjectionD11Device60_left rIL_upper2901ProjectionD11Device60_left 126 26 38 258133 2692183 = (333466, 5626685) := by decide +kernel
private theorem upper2901ProjectionD11Device60_left_3 : pluckerChunk 74 21 21 8 95 0 11 cML_upper2901ProjectionD11Device60_left rIL_upper2901ProjectionD11Device60_left 126 26 12 333466 5626685 = (341491, 6099219) := by decide +kernel
private theorem upper2901ProjectionD11Device60_left_4 : pluckerChunk 74 21 21 8 95 0 11 cML_upper2901ProjectionD11Device60_left rIL_upper2901ProjectionD11Device60_left 126 12 0 341491 6099219 = (341491, 6099219) := by decide +kernel
private theorem upper2901ProjectionD11Device60_left : pluckerUGFast 74 21 21 8 95 0 = (341491, 6099219) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device60_left root_upper2901ProjectionD11Device60_left cm_upper2901ProjectionD11Device60_left rl_upper2901ProjectionD11Device60_left
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device60_left_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device60_left_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device60_left_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device60_left_3]
  exact upper2901ProjectionD11Device60_left_4
theorem upper2901ProjectionD11Device60_ok : proved 2901 3100 upper2901ProjectionD11Device60 := by
  change skewCheck 2901 3100 319 0 ⟨54,74,21,21,8,14,203⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device60_count upper2901ProjectionD11Device60_rank upper2901ProjectionD11Device60_left upper2901ProjectionD11Device60_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece9

section BundlePiece10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper2901ProjectionD11Device61 : Device := ⟨⟨75,102,32,32,13,12,64⟩, 319, 0⟩
private theorem upper2901ProjectionD11Device61_count : triStatsFast 102 32 32 13 = (24360, 1430310, 494655) := by decide +kernel
private theorem upper2901ProjectionD11Device61_rank_0 : triRankChunk 75 32 32 13 70 33 0 = 286454 := by decide +kernel
private theorem upper2901ProjectionD11Device61_rank_1 : triRankChunk 75 32 32 13 33 0 286454 = 536144 := by decide +kernel
private theorem upper2901ProjectionD11Device61_rank : triRankFastB 75 102 32 32 13 = 536144 := by
  apply triRankFastB_of_chunk
  rw [show 102 + 1 = 70 + 33 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device61_rank_0]
  exact upper2901ProjectionD11Device61_rank_1
private def cML_upper2901ProjectionD11Device61_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_upper2901ProjectionD11Device61_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272]
private theorem cMF_upper2901ProjectionD11Device61_right : cFastB 32 32 13 134 32 32 = 280 := by decide +kernel
private theorem root_upper2901ProjectionD11Device61_right : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device61_right : buildCMid 32 32 13 134 (nmin (102 + 1) 32) 0 = cML_upper2901ProjectionD11Device61_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device61_right : buildRInf 12 280 200 1 = rIL_upper2901ProjectionD11Device61_right := by decide +kernel
private theorem upper2901ProjectionD11Device61_right_0 : pluckerChunk 102 32 32 13 134 12 16 cML_upper2901ProjectionD11Device61_right rIL_upper2901ProjectionD11Device61_right 280 26 140 0 0 = (136367, 2024959) := by decide +kernel
private theorem upper2901ProjectionD11Device61_right_1 : pluckerChunk 102 32 32 13 134 12 16 cML_upper2901ProjectionD11Device61_right rIL_upper2901ProjectionD11Device61_right 280 26 114 136367 2024959 = (579147, 12404418) := by decide +kernel
private theorem upper2901ProjectionD11Device61_right_2 : pluckerChunk 102 32 32 13 134 12 16 cML_upper2901ProjectionD11Device61_right rIL_upper2901ProjectionD11Device61_right 280 26 88 579147 12404418 = (856541, 25653290) := by decide +kernel
private theorem upper2901ProjectionD11Device61_right_3 : pluckerChunk 102 32 32 13 134 12 16 cML_upper2901ProjectionD11Device61_right rIL_upper2901ProjectionD11Device61_right 280 26 62 856541 25653290 = (947056, 32133043) := by decide +kernel
private theorem upper2901ProjectionD11Device61_right_4 : pluckerChunk 102 32 32 13 134 12 16 cML_upper2901ProjectionD11Device61_right rIL_upper2901ProjectionD11Device61_right 280 26 36 947056 32133043 = (947983, 32220085) := by decide +kernel
private theorem upper2901ProjectionD11Device61_right_5 : pluckerChunk 102 32 32 13 134 12 16 cML_upper2901ProjectionD11Device61_right rIL_upper2901ProjectionD11Device61_right 280 26 10 947983 32220085 = (947983, 32220085) := by decide +kernel
private theorem upper2901ProjectionD11Device61_right_6 : pluckerChunk 102 32 32 13 134 12 16 cML_upper2901ProjectionD11Device61_right rIL_upper2901ProjectionD11Device61_right 280 10 0 947983 32220085 = (947983, 32220085) := by decide +kernel
private theorem upper2901ProjectionD11Device61_right : pluckerUGFast 102 32 32 13 134 12 = (947983, 32220085) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device61_right root_upper2901ProjectionD11Device61_right cm_upper2901ProjectionD11Device61_right rl_upper2901ProjectionD11Device61_right
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device61_right_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device61_right_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device61_right_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device61_right_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device61_right_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device61_right_5]
  exact upper2901ProjectionD11Device61_right_6
private def cML_upper2901ProjectionD11Device61_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_upper2901ProjectionD11Device61_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272]
private theorem cMF_upper2901ProjectionD11Device61_left : cFastB 32 32 13 134 32 32 = 280 := by decide +kernel
private theorem root_upper2901ProjectionD11Device61_left : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device61_left : buildCMid 32 32 13 134 (nmin (102 + 1) 32) 0 = cML_upper2901ProjectionD11Device61_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device61_left : buildRInf 0 280 200 1 = rIL_upper2901ProjectionD11Device61_left := by decide +kernel
private theorem upper2901ProjectionD11Device61_left_0 : pluckerChunk 102 32 32 13 134 0 16 cML_upper2901ProjectionD11Device61_left rIL_upper2901ProjectionD11Device61_left 280 26 140 0 0 = (157115, 446935) := by decide +kernel
private theorem upper2901ProjectionD11Device61_left_1 : pluckerChunk 102 32 32 13 134 0 16 cML_upper2901ProjectionD11Device61_left rIL_upper2901ProjectionD11Device61_left 280 26 114 157115 446935 = (708842, 4997393) := by decide +kernel
private theorem upper2901ProjectionD11Device61_left_2 : pluckerChunk 102 32 32 13 134 0 16 cML_upper2901ProjectionD11Device61_left rIL_upper2901ProjectionD11Device61_left 280 26 88 708842 4997393 = (1132899, 16749224) := by decide +kernel
private theorem upper2901ProjectionD11Device61_left_3 : pluckerChunk 102 32 32 13 134 0 16 cML_upper2901ProjectionD11Device61_left rIL_upper2901ProjectionD11Device61_left 280 26 62 1132899 16749224 = (1368252, 29160080) := by decide +kernel
private theorem upper2901ProjectionD11Device61_left_4 : pluckerChunk 102 32 32 13 134 0 16 cML_upper2901ProjectionD11Device61_left rIL_upper2901ProjectionD11Device61_left 280 26 36 1368252 29160080 = (1428988, 33732699) := by decide +kernel
private theorem upper2901ProjectionD11Device61_left_5 : pluckerChunk 102 32 32 13 134 0 16 cML_upper2901ProjectionD11Device61_left rIL_upper2901ProjectionD11Device61_left 280 26 10 1428988 33732699 = (1429227, 33755821) := by decide +kernel
private theorem upper2901ProjectionD11Device61_left_6 : pluckerChunk 102 32 32 13 134 0 16 cML_upper2901ProjectionD11Device61_left rIL_upper2901ProjectionD11Device61_left 280 10 0 1429227 33755821 = (1429227, 33755821) := by decide +kernel
private theorem upper2901ProjectionD11Device61_left : pluckerUGFast 102 32 32 13 134 0 = (1429227, 33755821) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device61_left root_upper2901ProjectionD11Device61_left cm_upper2901ProjectionD11Device61_left rl_upper2901ProjectionD11Device61_left
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device61_left_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device61_left_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device61_left_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device61_left_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device61_left_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device61_left_5]
  exact upper2901ProjectionD11Device61_left_6
theorem upper2901ProjectionD11Device61_ok : proved 2901 3100 upper2901ProjectionD11Device61 := by
  change skewCheck 2901 3100 319 0 ⟨75,102,32,32,13,12,64⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device61_count upper2901ProjectionD11Device61_rank upper2901ProjectionD11Device61_left upper2901ProjectionD11Device61_right (by decide +kernel)

def upper2901ProjectionD11Device62 : Device := ⟨⟨61,83,26,26,11,11,71⟩, 319, 0⟩
private theorem upper2901ProjectionD11Device62_count : triStatsFast 83 26 26 11 = (13632, 651152, 225518) := by decide +kernel
private theorem upper2901ProjectionD11Device62_rank_0 : triRankChunk 61 26 26 11 70 14 0 = 216055 := by decide +kernel
private theorem upper2901ProjectionD11Device62_rank_1 : triRankChunk 61 26 26 11 14 0 216055 = 244562 := by decide +kernel
private theorem upper2901ProjectionD11Device62_rank : triRankFastB 61 83 26 26 11 = 244562 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device62_rank_0]
  exact upper2901ProjectionD11Device62_rank_1
private def cML_upper2901ProjectionD11Device62_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_upper2901ProjectionD11Device62_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182]
private theorem cMF_upper2901ProjectionD11Device62_right : cFastB 26 26 11 109 26 26 = 192 := by decide +kernel
private theorem root_upper2901ProjectionD11Device62_right : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device62_right : buildCMid 26 26 11 109 (nmin (83 + 1) 26) 0 = cML_upper2901ProjectionD11Device62_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device62_right : buildRInf 11 192 200 1 = rIL_upper2901ProjectionD11Device62_right := by decide +kernel
private theorem upper2901ProjectionD11Device62_right_0 : pluckerChunk 83 26 26 11 109 11 13 cML_upper2901ProjectionD11Device62_right rIL_upper2901ProjectionD11Device62_right 192 26 109 0 0 = (105053, 1457138) := by decide +kernel
private theorem upper2901ProjectionD11Device62_right_1 : pluckerChunk 83 26 26 11 109 11 13 cML_upper2901ProjectionD11Device62_right rIL_upper2901ProjectionD11Device62_right 192 26 83 105053 1457138 = (323447, 7172375) := by decide +kernel
private theorem upper2901ProjectionD11Device62_right_2 : pluckerChunk 83 26 26 11 109 11 13 cML_upper2901ProjectionD11Device62_right rIL_upper2901ProjectionD11Device62_right 192 26 57 323447 7172375 = (412136, 11659174) := by decide +kernel
private theorem upper2901ProjectionD11Device62_right_3 : pluckerChunk 83 26 26 11 109 11 13 cML_upper2901ProjectionD11Device62_right rIL_upper2901ProjectionD11Device62_right 192 26 31 412136 11659174 = (415656, 11909647) := by decide +kernel
private theorem upper2901ProjectionD11Device62_right_4 : pluckerChunk 83 26 26 11 109 11 13 cML_upper2901ProjectionD11Device62_right rIL_upper2901ProjectionD11Device62_right 192 26 5 415656 11909647 = (415656, 11909647) := by decide +kernel
private theorem upper2901ProjectionD11Device62_right_5 : pluckerChunk 83 26 26 11 109 11 13 cML_upper2901ProjectionD11Device62_right rIL_upper2901ProjectionD11Device62_right 192 5 0 415656 11909647 = (415656, 11909647) := by decide +kernel
private theorem upper2901ProjectionD11Device62_right : pluckerUGFast 83 26 26 11 109 11 = (415656, 11909647) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device62_right root_upper2901ProjectionD11Device62_right cm_upper2901ProjectionD11Device62_right rl_upper2901ProjectionD11Device62_right
  rw [show 26 + 109 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device62_right_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device62_right_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device62_right_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device62_right_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device62_right_4]
  exact upper2901ProjectionD11Device62_right_5
private def cML_upper2901ProjectionD11Device62_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_upper2901ProjectionD11Device62_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182]
private theorem cMF_upper2901ProjectionD11Device62_left : cFastB 26 26 11 109 26 26 = 192 := by decide +kernel
private theorem root_upper2901ProjectionD11Device62_left : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device62_left : buildCMid 26 26 11 109 (nmin (83 + 1) 26) 0 = cML_upper2901ProjectionD11Device62_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device62_left : buildRInf 0 192 200 1 = rIL_upper2901ProjectionD11Device62_left := by decide +kernel
private theorem upper2901ProjectionD11Device62_left_0 : pluckerChunk 83 26 26 11 109 0 13 cML_upper2901ProjectionD11Device62_left rIL_upper2901ProjectionD11Device62_left 192 26 109 0 0 = (124049, 354482) := by decide +kernel
private theorem upper2901ProjectionD11Device62_left_1 : pluckerChunk 83 26 26 11 109 0 13 cML_upper2901ProjectionD11Device62_left rIL_upper2901ProjectionD11Device62_left 192 26 83 124049 354482 = (421111, 3618646) := by decide +kernel
private theorem upper2901ProjectionD11Device62_left_2 : pluckerChunk 83 26 26 11 109 0 13 cML_upper2901ProjectionD11Device62_left rIL_upper2901ProjectionD11Device62_left 192 26 57 421111 3618646 = (598301, 9605432) := by decide +kernel
private theorem upper2901ProjectionD11Device62_left_3 : pluckerChunk 83 26 26 11 109 0 13 cML_upper2901ProjectionD11Device62_left rIL_upper2901ProjectionD11Device62_left 192 26 31 598301 9605432 = (650539, 12562847) := by decide +kernel
private theorem upper2901ProjectionD11Device62_left_4 : pluckerChunk 83 26 26 11 109 0 13 cML_upper2901ProjectionD11Device62_left rIL_upper2901ProjectionD11Device62_left 192 26 5 650539 12562847 = (650945, 12594044) := by decide +kernel
private theorem upper2901ProjectionD11Device62_left_5 : pluckerChunk 83 26 26 11 109 0 13 cML_upper2901ProjectionD11Device62_left rIL_upper2901ProjectionD11Device62_left 192 5 0 650945 12594044 = (650945, 12594044) := by decide +kernel
private theorem upper2901ProjectionD11Device62_left : pluckerUGFast 83 26 26 11 109 0 = (650945, 12594044) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device62_left root_upper2901ProjectionD11Device62_left cm_upper2901ProjectionD11Device62_left rl_upper2901ProjectionD11Device62_left
  rw [show 26 + 109 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device62_left_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device62_left_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device62_left_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device62_left_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device62_left_4]
  exact upper2901ProjectionD11Device62_left_5
theorem upper2901ProjectionD11Device62_ok : proved 2901 3100 upper2901ProjectionD11Device62 := by
  change skewCheck 2901 3100 319 0 ⟨61,83,26,26,11,11,71⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device62_count upper2901ProjectionD11Device62_rank upper2901ProjectionD11Device62_left upper2901ProjectionD11Device62_right (by decide +kernel)

def upper2901ProjectionD11Device63 : Device := ⟨⟨60,82,25,25,10,8,60⟩, 319, 0⟩
private theorem upper2901ProjectionD11Device63_count : triStatsFast 82 25 25 10 = (12408, 583528, 196130) := by decide +kernel
private theorem upper2901ProjectionD11Device63_rank_0 : triRankChunk 60 25 25 10 70 13 0 = 195774 := by decide +kernel
private theorem upper2901ProjectionD11Device63_rank_1 : triRankChunk 60 25 25 10 13 0 195774 = 218786 := by decide +kernel
private theorem upper2901ProjectionD11Device63_rank : triRankFastB 60 82 25 25 10 = 218786 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device63_rank_0]
  exact upper2901ProjectionD11Device63_rank_1
private def cML_upper2901ProjectionD11Device63_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_upper2901ProjectionD11Device63_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_upper2901ProjectionD11Device63_right : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_upper2901ProjectionD11Device63_right : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device63_right : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_upper2901ProjectionD11Device63_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device63_right : buildRInf 8 176 200 1 = rIL_upper2901ProjectionD11Device63_right := by decide +kernel
private theorem upper2901ProjectionD11Device63_right_0 : pluckerChunk 82 25 25 10 107 8 13 cML_upper2901ProjectionD11Device63_right rIL_upper2901ProjectionD11Device63_right 176 26 106 0 0 = (107847, 1175724) := by decide +kernel
private theorem upper2901ProjectionD11Device63_right_1 : pluckerChunk 82 25 25 10 107 8 13 cML_upper2901ProjectionD11Device63_right rIL_upper2901ProjectionD11Device63_right 176 26 80 107847 1175724 = (316372, 6153765) := by decide +kernel
private theorem upper2901ProjectionD11Device63_right_2 : pluckerChunk 82 25 25 10 107 8 13 cML_upper2901ProjectionD11Device63_right rIL_upper2901ProjectionD11Device63_right 176 26 54 316372 6153765 = (406036, 10495259) := by decide +kernel
private theorem upper2901ProjectionD11Device63_right_3 : pluckerChunk 82 25 25 10 107 8 13 cML_upper2901ProjectionD11Device63_right rIL_upper2901ProjectionD11Device63_right 176 26 28 406036 10495259 = (411238, 10853086) := by decide +kernel
private theorem upper2901ProjectionD11Device63_right_4 : pluckerChunk 82 25 25 10 107 8 13 cML_upper2901ProjectionD11Device63_right rIL_upper2901ProjectionD11Device63_right 176 26 2 411238 10853086 = (411238, 10853086) := by decide +kernel
private theorem upper2901ProjectionD11Device63_right_5 : pluckerChunk 82 25 25 10 107 8 13 cML_upper2901ProjectionD11Device63_right rIL_upper2901ProjectionD11Device63_right 176 2 0 411238 10853086 = (411238, 10853086) := by decide +kernel
private theorem upper2901ProjectionD11Device63_right : pluckerUGFast 82 25 25 10 107 8 = (411238, 10853086) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device63_right root_upper2901ProjectionD11Device63_right cm_upper2901ProjectionD11Device63_right rl_upper2901ProjectionD11Device63_right
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device63_right_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device63_right_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device63_right_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device63_right_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device63_right_4]
  exact upper2901ProjectionD11Device63_right_5
private def cML_upper2901ProjectionD11Device63_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_upper2901ProjectionD11Device63_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169]
private theorem cMF_upper2901ProjectionD11Device63_left : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_upper2901ProjectionD11Device63_left : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device63_left : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_upper2901ProjectionD11Device63_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device63_left : buildRInf 0 176 200 1 = rIL_upper2901ProjectionD11Device63_left := by decide +kernel
private theorem upper2901ProjectionD11Device63_left_0 : pluckerChunk 82 25 25 10 107 0 13 cML_upper2901ProjectionD11Device63_left rIL_upper2901ProjectionD11Device63_left 176 26 106 0 0 = (121613, 349557) := by decide +kernel
private theorem upper2901ProjectionD11Device63_left_1 : pluckerChunk 82 25 25 10 107 0 13 cML_upper2901ProjectionD11Device63_left rIL_upper2901ProjectionD11Device63_left 176 26 80 121613 349557 = (387636, 3483920) := by decide +kernel
private theorem upper2901ProjectionD11Device63_left_2 : pluckerChunk 82 25 25 10 107 0 13 cML_upper2901ProjectionD11Device63_left rIL_upper2901ProjectionD11Device63_left 176 26 54 387636 3483920 = (541894, 8883262) := by decide +kernel
private theorem upper2901ProjectionD11Device63_left_3 : pluckerChunk 82 25 25 10 107 0 13 cML_upper2901ProjectionD11Device63_left rIL_upper2901ProjectionD11Device63_left 176 26 28 541894 8883262 = (582962, 11242212) := by decide +kernel
private theorem upper2901ProjectionD11Device63_left_4 : pluckerChunk 82 25 25 10 107 0 13 cML_upper2901ProjectionD11Device63_left rIL_upper2901ProjectionD11Device63_left 176 26 2 582962 11242212 = (583055, 11249487) := by decide +kernel
private theorem upper2901ProjectionD11Device63_left_5 : pluckerChunk 82 25 25 10 107 0 13 cML_upper2901ProjectionD11Device63_left rIL_upper2901ProjectionD11Device63_left 176 2 0 583055 11249487 = (583055, 11249487) := by decide +kernel
private theorem upper2901ProjectionD11Device63_left : pluckerUGFast 82 25 25 10 107 0 = (583055, 11249487) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device63_left root_upper2901ProjectionD11Device63_left cm_upper2901ProjectionD11Device63_left rl_upper2901ProjectionD11Device63_left
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device63_left_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device63_left_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device63_left_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device63_left_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device63_left_4]
  exact upper2901ProjectionD11Device63_left_5
theorem upper2901ProjectionD11Device63_ok : proved 2901 3100 upper2901ProjectionD11Device63 := by
  change skewCheck 2901 3100 319 0 ⟨60,82,25,25,10,8,60⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device63_count upper2901ProjectionD11Device63_rank upper2901ProjectionD11Device63_left upper2901ProjectionD11Device63_right (by decide +kernel)

def upper2901ProjectionD11Device64 : Device := ⟨⟨57,78,23,23,9,7,62⟩, 319, 0⟩
private theorem upper2901ProjectionD11Device64_count : triStatsFast 78 23 23 9 = (10125, 451075, 146825) := by decide +kernel
private theorem upper2901ProjectionD11Device64_rank_0 : triRankChunk 57 23 23 9 70 9 0 = 162009 := by decide +kernel
private theorem upper2901ProjectionD11Device64_rank_1 : triRankChunk 57 23 23 9 9 0 162009 = 170424 := by decide +kernel
private theorem upper2901ProjectionD11Device64_rank : triRankFastB 57 78 23 23 9 = 170424 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD11Device64_rank_0]
  exact upper2901ProjectionD11Device64_rank_1
private def cML_upper2901ProjectionD11Device64_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_upper2901ProjectionD11Device64_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141]
private theorem cMF_upper2901ProjectionD11Device64_right : cFastB 23 23 9 101 23 23 = 150 := by decide +kernel
private theorem root_upper2901ProjectionD11Device64_right : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device64_right : buildCMid 23 23 9 101 (nmin (78 + 1) 23) 0 = cML_upper2901ProjectionD11Device64_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device64_right : buildRInf 7 150 200 1 = rIL_upper2901ProjectionD11Device64_right := by decide +kernel
private theorem upper2901ProjectionD11Device64_right_0 : pluckerChunk 78 23 23 9 101 7 12 cML_upper2901ProjectionD11Device64_right rIL_upper2901ProjectionD11Device64_right 150 26 98 0 0 = (99622, 1007940) := by decide +kernel
private theorem upper2901ProjectionD11Device64_right_1 : pluckerChunk 78 23 23 9 101 7 12 cML_upper2901ProjectionD11Device64_right rIL_upper2901ProjectionD11Device64_right 150 26 72 99622 1007940 = (262793, 5001150) := by decide +kernel
private theorem upper2901ProjectionD11Device64_right_2 : pluckerChunk 78 23 23 9 101 7 12 cML_upper2901ProjectionD11Device64_right rIL_upper2901ProjectionD11Device64_right 150 26 46 262793 5001150 = (324745, 8007557) := by decide +kernel
private theorem upper2901ProjectionD11Device64_right_3 : pluckerChunk 78 23 23 9 101 7 12 cML_upper2901ProjectionD11Device64_right rIL_upper2901ProjectionD11Device64_right 150 26 20 324745 8007557 = (326249, 8111038) := by decide +kernel
private theorem upper2901ProjectionD11Device64_right_4 : pluckerChunk 78 23 23 9 101 7 12 cML_upper2901ProjectionD11Device64_right rIL_upper2901ProjectionD11Device64_right 150 20 0 326249 8111038 = (326249, 8111038) := by decide +kernel
private theorem upper2901ProjectionD11Device64_right : pluckerUGFast 78 23 23 9 101 7 = (326249, 8111038) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device64_right root_upper2901ProjectionD11Device64_right cm_upper2901ProjectionD11Device64_right rl_upper2901ProjectionD11Device64_right
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device64_right_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device64_right_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device64_right_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device64_right_3]
  exact upper2901ProjectionD11Device64_right_4
private def cML_upper2901ProjectionD11Device64_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_upper2901ProjectionD11Device64_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144]
private theorem cMF_upper2901ProjectionD11Device64_left : cFastB 23 23 9 101 23 23 = 150 := by decide +kernel
private theorem root_upper2901ProjectionD11Device64_left : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device64_left : buildCMid 23 23 9 101 (nmin (78 + 1) 23) 0 = cML_upper2901ProjectionD11Device64_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device64_left : buildRInf 0 150 200 1 = rIL_upper2901ProjectionD11Device64_left := by decide +kernel
private theorem upper2901ProjectionD11Device64_left_0 : pluckerChunk 78 23 23 9 101 0 12 cML_upper2901ProjectionD11Device64_left rIL_upper2901ProjectionD11Device64_left 150 26 98 0 0 = (111560, 329754) := by decide +kernel
private theorem upper2901ProjectionD11Device64_left_1 : pluckerChunk 78 23 23 9 101 0 12 cML_upper2901ProjectionD11Device64_left rIL_upper2901ProjectionD11Device64_left 150 26 72 111560 329754 = (319887, 3100754) := by decide +kernel
private theorem upper2901ProjectionD11Device64_left_2 : pluckerChunk 78 23 23 9 101 0 12 cML_upper2901ProjectionD11Device64_left rIL_upper2901ProjectionD11Device64_left 150 26 46 319887 3100754 = (430465, 7197249) := by decide +kernel
private theorem upper2901ProjectionD11Device64_left_3 : pluckerChunk 78 23 23 9 101 0 12 cML_upper2901ProjectionD11Device64_left rIL_upper2901ProjectionD11Device64_left 150 26 20 430465 7197249 = (450623, 8369412) := by decide +kernel
private theorem upper2901ProjectionD11Device64_left_4 : pluckerChunk 78 23 23 9 101 0 12 cML_upper2901ProjectionD11Device64_left rIL_upper2901ProjectionD11Device64_left 150 20 0 450623 8369412 = (450623, 8369412) := by decide +kernel
private theorem upper2901ProjectionD11Device64_left : pluckerUGFast 78 23 23 9 101 0 = (450623, 8369412) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device64_left root_upper2901ProjectionD11Device64_left cm_upper2901ProjectionD11Device64_left rl_upper2901ProjectionD11Device64_left
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device64_left_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device64_left_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device64_left_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device64_left_3]
  exact upper2901ProjectionD11Device64_left_4
theorem upper2901ProjectionD11Device64_ok : proved 2901 3100 upper2901ProjectionD11Device64 := by
  change skewCheck 2901 3100 319 0 ⟨57,78,23,23,9,7,62⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device64_count upper2901ProjectionD11Device64_rank upper2901ProjectionD11Device64_left upper2901ProjectionD11Device64_right (by decide +kernel)

def upper2901ProjectionD11Device65 : Device := ⟨⟨50,68,20,20,8,6,68⟩, 319, 0⟩
private theorem upper2901ProjectionD11Device65_count : triStatsFast 68 20 20 8 = (6903, 268008, 87144) := by decide +kernel
private theorem upper2901ProjectionD11Device65_rank_0 : triRankChunk 50 20 20 8 69 0 0 = 103004 := by decide +kernel
private theorem upper2901ProjectionD11Device65_rank : triRankFastB 50 68 20 20 8 = 103004 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device65_rank_0
private def cML_upper2901ProjectionD11Device65_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_upper2901ProjectionD11Device65_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106]
private theorem cMF_upper2901ProjectionD11Device65_right : cFastB 20 20 8 88 20 20 = 117 := by decide +kernel
private theorem root_upper2901ProjectionD11Device65_right : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device65_right : buildCMid 20 20 8 88 (nmin (68 + 1) 20) 0 = cML_upper2901ProjectionD11Device65_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device65_right : buildRInf 6 117 200 1 = rIL_upper2901ProjectionD11Device65_right := by decide +kernel
private theorem upper2901ProjectionD11Device65_right_0 : pluckerChunk 68 20 20 8 88 6 10 cML_upper2901ProjectionD11Device65_right rIL_upper2901ProjectionD11Device65_right 117 26 82 0 0 = (77459, 752159) := by decide +kernel
private theorem upper2901ProjectionD11Device65_right_1 : pluckerChunk 68 20 20 8 88 6 10 cML_upper2901ProjectionD11Device65_right rIL_upper2901ProjectionD11Device65_right 117 26 56 77459 752159 = (173932, 3227593) := by decide +kernel
private theorem upper2901ProjectionD11Device65_right_2 : pluckerChunk 68 20 20 8 88 6 10 cML_upper2901ProjectionD11Device65_right rIL_upper2901ProjectionD11Device65_right 117 26 30 173932 3227593 = (195059, 4228515) := by decide +kernel
private theorem upper2901ProjectionD11Device65_right_3 : pluckerChunk 68 20 20 8 88 6 10 cML_upper2901ProjectionD11Device65_right rIL_upper2901ProjectionD11Device65_right 117 26 4 195059 4228515 = (195059, 4228515) := by decide +kernel
private theorem upper2901ProjectionD11Device65_right_4 : pluckerChunk 68 20 20 8 88 6 10 cML_upper2901ProjectionD11Device65_right rIL_upper2901ProjectionD11Device65_right 117 4 0 195059 4228515 = (195059, 4228515) := by decide +kernel
private theorem upper2901ProjectionD11Device65_right : pluckerUGFast 68 20 20 8 88 6 = (195059, 4228515) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device65_right root_upper2901ProjectionD11Device65_right cm_upper2901ProjectionD11Device65_right rl_upper2901ProjectionD11Device65_right
  rw [show 20 + 88 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device65_right_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device65_right_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device65_right_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device65_right_3]
  exact upper2901ProjectionD11Device65_right_4
private def cML_upper2901ProjectionD11Device65_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_upper2901ProjectionD11Device65_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem cMF_upper2901ProjectionD11Device65_left : cFastB 20 20 8 88 20 20 = 117 := by decide +kernel
private theorem root_upper2901ProjectionD11Device65_left : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device65_left : buildCMid 20 20 8 88 (nmin (68 + 1) 20) 0 = cML_upper2901ProjectionD11Device65_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device65_left : buildRInf 0 117 200 1 = rIL_upper2901ProjectionD11Device65_left := by decide +kernel
private theorem upper2901ProjectionD11Device65_left_0 : pluckerChunk 68 20 20 8 88 0 10 cML_upper2901ProjectionD11Device65_left rIL_upper2901ProjectionD11Device65_left 117 26 82 0 0 = (87469, 279929) := by decide +kernel
private theorem upper2901ProjectionD11Device65_left_1 : pluckerChunk 68 20 20 8 88 0 10 cML_upper2901ProjectionD11Device65_left rIL_upper2901ProjectionD11Device65_left 117 26 56 87469 279929 = (215600, 2285872) := by decide +kernel
private theorem upper2901ProjectionD11Device65_left_2 : pluckerChunk 68 20 20 8 88 0 10 cML_upper2901ProjectionD11Device65_left rIL_upper2901ProjectionD11Device65_left 117 26 30 215600 2285872 = (265932, 4251913) := by decide +kernel
private theorem upper2901ProjectionD11Device65_left_3 : pluckerChunk 68 20 20 8 88 0 10 cML_upper2901ProjectionD11Device65_left rIL_upper2901ProjectionD11Device65_left 117 26 4 265932 4251913 = (267837, 4362767) := by decide +kernel
private theorem upper2901ProjectionD11Device65_left_4 : pluckerChunk 68 20 20 8 88 0 10 cML_upper2901ProjectionD11Device65_left rIL_upper2901ProjectionD11Device65_left 117 4 0 267837 4362767 = (267837, 4362767) := by decide +kernel
private theorem upper2901ProjectionD11Device65_left : pluckerUGFast 68 20 20 8 88 0 = (267837, 4362767) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device65_left root_upper2901ProjectionD11Device65_left cm_upper2901ProjectionD11Device65_left rl_upper2901ProjectionD11Device65_left
  rw [show 20 + 88 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device65_left_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device65_left_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device65_left_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device65_left_3]
  exact upper2901ProjectionD11Device65_left_4
theorem upper2901ProjectionD11Device65_ok : proved 2901 3100 upper2901ProjectionD11Device65 := by
  change skewCheck 2901 3100 319 0 ⟨50,68,20,20,8,6,68⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device65_count upper2901ProjectionD11Device65_rank upper2901ProjectionD11Device65_left upper2901ProjectionD11Device65_right (by decide +kernel)

def upper2901ProjectionD11Device66 : Device := ⟨⟨44,60,18,18,7,3,55⟩, 319, 0⟩
private theorem upper2901ProjectionD11Device66_count : triStatsFast 60 18 18 7 = (4992, 171400, 56384) := by decide +kernel
private theorem upper2901ProjectionD11Device66_rank_0 : triRankChunk 44 18 18 7 61 0 0 = 65271 := by decide +kernel
private theorem upper2901ProjectionD11Device66_rank : triRankFastB 44 60 18 18 7 = 65271 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device66_rank_0
private def cML_upper2901ProjectionD11Device66_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_upper2901ProjectionD11Device66_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92]
private theorem cMF_upper2901ProjectionD11Device66_right : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_upper2901ProjectionD11Device66_right : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device66_right : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_upper2901ProjectionD11Device66_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device66_right : buildRInf 3 96 200 1 = rIL_upper2901ProjectionD11Device66_right := by decide +kernel
private theorem upper2901ProjectionD11Device66_right_0 : pluckerChunk 60 18 18 7 78 3 9 cML_upper2901ProjectionD11Device66_right rIL_upper2901ProjectionD11Device66_right 96 26 70 0 0 = (63555, 446917) := by decide +kernel
private theorem upper2901ProjectionD11Device66_right_1 : pluckerChunk 60 18 18 7 78 3 9 cML_upper2901ProjectionD11Device66_right rIL_upper2901ProjectionD11Device66_right 96 26 44 63555 446917 = (130552, 1996648) := by decide +kernel
private theorem upper2901ProjectionD11Device66_right_2 : pluckerChunk 60 18 18 7 78 3 9 cML_upper2901ProjectionD11Device66_right rIL_upper2901ProjectionD11Device66_right 96 26 18 130552 1996648 = (140381, 2425278) := by decide +kernel
private theorem upper2901ProjectionD11Device66_right_3 : pluckerChunk 60 18 18 7 78 3 9 cML_upper2901ProjectionD11Device66_right rIL_upper2901ProjectionD11Device66_right 96 18 0 140381 2425278 = (140381, 2425278) := by decide +kernel
private theorem upper2901ProjectionD11Device66_right : pluckerUGFast 60 18 18 7 78 3 = (140381, 2425278) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device66_right root_upper2901ProjectionD11Device66_right cm_upper2901ProjectionD11Device66_right rl_upper2901ProjectionD11Device66_right
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device66_right_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device66_right_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device66_right_2]
  exact upper2901ProjectionD11Device66_right_3
private def cML_upper2901ProjectionD11Device66_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_upper2901ProjectionD11Device66_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_upper2901ProjectionD11Device66_left : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_upper2901ProjectionD11Device66_left : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device66_left : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_upper2901ProjectionD11Device66_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device66_left : buildRInf 0 96 200 1 = rIL_upper2901ProjectionD11Device66_left := by decide +kernel
private theorem upper2901ProjectionD11Device66_left_0 : pluckerChunk 60 18 18 7 78 0 9 cML_upper2901ProjectionD11Device66_left rIL_upper2901ProjectionD11Device66_left 96 26 70 0 0 = (68546, 239389) := by decide +kernel
private theorem upper2901ProjectionD11Device66_left_1 : pluckerChunk 60 18 18 7 78 0 9 cML_upper2901ProjectionD11Device66_left rIL_upper2901ProjectionD11Device66_left 96 26 44 68546 239389 = (150859, 1666510) := by decide +kernel
private theorem upper2901ProjectionD11Device66_left_2 : pluckerChunk 60 18 18 7 78 0 9 cML_upper2901ProjectionD11Device66_left rIL_upper2901ProjectionD11Device66_left 96 26 18 150859 1666510 = (171250, 2463168) := by decide +kernel
private theorem upper2901ProjectionD11Device66_left_3 : pluckerChunk 60 18 18 7 78 0 9 cML_upper2901ProjectionD11Device66_left rIL_upper2901ProjectionD11Device66_left 96 18 0 171250 2463168 = (171250, 2463168) := by decide +kernel
private theorem upper2901ProjectionD11Device66_left : pluckerUGFast 60 18 18 7 78 0 = (171250, 2463168) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device66_left root_upper2901ProjectionD11Device66_left cm_upper2901ProjectionD11Device66_left rl_upper2901ProjectionD11Device66_left
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device66_left_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device66_left_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device66_left_2]
  exact upper2901ProjectionD11Device66_left_3
theorem upper2901ProjectionD11Device66_ok : proved 2901 3100 upper2901ProjectionD11Device66 := by
  change skewCheck 2901 3100 319 0 ⟨44,60,18,18,7,3,55⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device66_count upper2901ProjectionD11Device66_rank upper2901ProjectionD11Device66_left upper2901ProjectionD11Device66_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece10

section BundlePiece11

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper2901ProjectionD11Device67 : Device := ⟨⟨40,55,16,16,6,2,59⟩, 319, 0⟩
private theorem upper2901ProjectionD11Device67_count : triStatsFast 55 16 16 6 = (3696, 115885, 36890) := by decide +kernel
private theorem upper2901ProjectionD11Device67_rank_0 : triRankChunk 40 16 16 6 56 0 0 = 43771 := by decide +kernel
private theorem upper2901ProjectionD11Device67_rank : triRankFastB 40 55 16 16 6 = 43771 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device67_rank_0
private def cML_upper2901ProjectionD11Device67_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_upper2901ProjectionD11Device67_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72]
private theorem cMF_upper2901ProjectionD11Device67_right : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem root_upper2901ProjectionD11Device67_right : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device67_right : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_upper2901ProjectionD11Device67_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device67_right : buildRInf 2 77 200 1 = rIL_upper2901ProjectionD11Device67_right := by decide +kernel
private theorem upper2901ProjectionD11Device67_right_0 : pluckerChunk 55 16 16 6 71 2 8 cML_upper2901ProjectionD11Device67_right rIL_upper2901ProjectionD11Device67_right 77 26 61 0 0 = (51117, 331433) := by decide +kernel
private theorem upper2901ProjectionD11Device67_right_1 : pluckerChunk 55 16 16 6 71 2 8 cML_upper2901ProjectionD11Device67_right rIL_upper2901ProjectionD11Device67_right 77 26 35 51117 331433 = (95876, 1368248) := by decide +kernel
private theorem upper2901ProjectionD11Device67_right_2 : pluckerChunk 55 16 16 6 71 2 8 cML_upper2901ProjectionD11Device67_right rIL_upper2901ProjectionD11Device67_right 77 26 9 95876 1368248 = (99707, 1531736) := by decide +kernel
private theorem upper2901ProjectionD11Device67_right_3 : pluckerChunk 55 16 16 6 71 2 8 cML_upper2901ProjectionD11Device67_right rIL_upper2901ProjectionD11Device67_right 77 9 0 99707 1531736 = (99707, 1531736) := by decide +kernel
private theorem upper2901ProjectionD11Device67_right : pluckerUGFast 55 16 16 6 71 2 = (99707, 1531736) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device67_right root_upper2901ProjectionD11Device67_right cm_upper2901ProjectionD11Device67_right rl_upper2901ProjectionD11Device67_right
  rw [show 16 + 71 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device67_right_0]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device67_right_1]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device67_right_2]
  exact upper2901ProjectionD11Device67_right_3
private def cML_upper2901ProjectionD11Device67_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_upper2901ProjectionD11Device67_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_upper2901ProjectionD11Device67_left : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem root_upper2901ProjectionD11Device67_left : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device67_left : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_upper2901ProjectionD11Device67_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device67_left : buildRInf 0 77 200 1 = rIL_upper2901ProjectionD11Device67_left := by decide +kernel
private theorem upper2901ProjectionD11Device67_left_0 : pluckerChunk 55 16 16 6 71 0 8 cML_upper2901ProjectionD11Device67_left rIL_upper2901ProjectionD11Device67_left 77 26 61 0 0 = (54362, 212155) := by decide +kernel
private theorem upper2901ProjectionD11Device67_left_1 : pluckerChunk 55 16 16 6 71 0 8 cML_upper2901ProjectionD11Device67_left rIL_upper2901ProjectionD11Device67_left 77 26 35 54362 212155 = (107837, 1235982) := by decide +kernel
private theorem upper2901ProjectionD11Device67_left_2 : pluckerChunk 55 16 16 6 71 0 8 cML_upper2901ProjectionD11Device67_left rIL_upper2901ProjectionD11Device67_left 77 26 9 107837 1235982 = (115747, 1547490) := by decide +kernel
private theorem upper2901ProjectionD11Device67_left_3 : pluckerChunk 55 16 16 6 71 0 8 cML_upper2901ProjectionD11Device67_left rIL_upper2901ProjectionD11Device67_left 77 9 0 115747 1547490 = (115747, 1547490) := by decide +kernel
private theorem upper2901ProjectionD11Device67_left : pluckerUGFast 55 16 16 6 71 0 = (115747, 1547490) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device67_left root_upper2901ProjectionD11Device67_left cm_upper2901ProjectionD11Device67_left rl_upper2901ProjectionD11Device67_left
  rw [show 16 + 71 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device67_left_0]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device67_left_1]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device67_left_2]
  exact upper2901ProjectionD11Device67_left_3
theorem upper2901ProjectionD11Device67_ok : proved 2901 3100 upper2901ProjectionD11Device67 := by
  change skewCheck 2901 3100 319 0 ⟨40,55,16,16,6,2,59⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device67_count upper2901ProjectionD11Device67_rank upper2901ProjectionD11Device67_left upper2901ProjectionD11Device67_right (by decide +kernel)

def upper2901ProjectionD11Device68 : Device := ⟨⟨38,52,15,15,5,1,59⟩, 319, 0⟩
private theorem upper2901ProjectionD11Device68_count : triStatsFast 52 15 15 5 = (3003, 88913, 27585) := by decide +kernel
private theorem upper2901ProjectionD11Device68_rank_0 : triRankChunk 38 15 15 5 53 0 0 = 34116 := by decide +kernel
private theorem upper2901ProjectionD11Device68_rank : triRankFastB 38 52 15 15 5 = 34116 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device68_rank_0
private def cML_upper2901ProjectionD11Device68_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_upper2901ProjectionD11Device68_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem cMF_upper2901ProjectionD11Device68_right : cFastB 15 15 5 67 15 15 = 66 := by decide +kernel
private theorem root_upper2901ProjectionD11Device68_right : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device68_right : buildCMid 15 15 5 67 (nmin (52 + 1) 15) 0 = cML_upper2901ProjectionD11Device68_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device68_right : buildRInf 1 66 200 1 = rIL_upper2901ProjectionD11Device68_right := by decide +kernel
private theorem upper2901ProjectionD11Device68_right_0 : pluckerChunk 52 15 15 5 67 1 8 cML_upper2901ProjectionD11Device68_right rIL_upper2901ProjectionD11Device68_right 66 26 56 0 0 = (44121, 247920) := by decide +kernel
private theorem upper2901ProjectionD11Device68_right_1 : pluckerChunk 52 15 15 5 67 1 8 cML_upper2901ProjectionD11Device68_right rIL_upper2901ProjectionD11Device68_right 66 26 30 44121 247920 = (79299, 1031053) := by decide +kernel
private theorem upper2901ProjectionD11Device68_right_2 : pluckerChunk 52 15 15 5 67 1 8 cML_upper2901ProjectionD11Device68_right rIL_upper2901ProjectionD11Device68_right 66 26 4 79299 1031053 = (81557, 1124599) := by decide +kernel
private theorem upper2901ProjectionD11Device68_right_3 : pluckerChunk 52 15 15 5 67 1 8 cML_upper2901ProjectionD11Device68_right rIL_upper2901ProjectionD11Device68_right 66 4 0 81557 1124599 = (81557, 1124599) := by decide +kernel
private theorem upper2901ProjectionD11Device68_right : pluckerUGFast 52 15 15 5 67 1 = (81557, 1124599) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device68_right root_upper2901ProjectionD11Device68_right cm_upper2901ProjectionD11Device68_right rl_upper2901ProjectionD11Device68_right
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device68_right_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device68_right_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device68_right_2]
  exact upper2901ProjectionD11Device68_right_3
private def cML_upper2901ProjectionD11Device68_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_upper2901ProjectionD11Device68_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_upper2901ProjectionD11Device68_left : cFastB 15 15 5 67 15 15 = 66 := by decide +kernel
private theorem root_upper2901ProjectionD11Device68_left : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device68_left : buildCMid 15 15 5 67 (nmin (52 + 1) 15) 0 = cML_upper2901ProjectionD11Device68_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device68_left : buildRInf 0 66 200 1 = rIL_upper2901ProjectionD11Device68_left := by decide +kernel
private theorem upper2901ProjectionD11Device68_left_0 : pluckerChunk 52 15 15 5 67 0 8 cML_upper2901ProjectionD11Device68_left rIL_upper2901ProjectionD11Device68_left 66 26 56 0 0 = (45707, 193583) := by decide +kernel
private theorem upper2901ProjectionD11Device68_left_1 : pluckerChunk 52 15 15 5 67 0 8 cML_upper2901ProjectionD11Device68_left rIL_upper2901ProjectionD11Device68_left 66 26 30 45707 193583 = (84931, 983916) := by decide +kernel
private theorem upper2901ProjectionD11Device68_left_2 : pluckerChunk 52 15 15 5 67 0 8 cML_upper2901ProjectionD11Device68_left rIL_upper2901ProjectionD11Device68_left 66 26 4 84931 983916 = (88615, 1129891) := by decide +kernel
private theorem upper2901ProjectionD11Device68_left_3 : pluckerChunk 52 15 15 5 67 0 8 cML_upper2901ProjectionD11Device68_left rIL_upper2901ProjectionD11Device68_left 66 4 0 88615 1129891 = (88615, 1129891) := by decide +kernel
private theorem upper2901ProjectionD11Device68_left : pluckerUGFast 52 15 15 5 67 0 = (88615, 1129891) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device68_left root_upper2901ProjectionD11Device68_left cm_upper2901ProjectionD11Device68_left rl_upper2901ProjectionD11Device68_left
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device68_left_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device68_left_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device68_left_2]
  exact upper2901ProjectionD11Device68_left_3
theorem upper2901ProjectionD11Device68_ok : proved 2901 3100 upper2901ProjectionD11Device68 := by
  change skewCheck 2901 3100 319 0 ⟨38,52,15,15,5,1,59⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device68_count upper2901ProjectionD11Device68_rank upper2901ProjectionD11Device68_left upper2901ProjectionD11Device68_right (by decide +kernel)

def upper2901ProjectionD11Device69 : Device := ⟨⟨33,45,13,13,5,1,82⟩, 319, 0⟩
private theorem upper2901ProjectionD11Device69_count : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel
private theorem upper2901ProjectionD11Device69_rank_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
private theorem upper2901ProjectionD11Device69_rank : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device69_rank_0
private def cML_upper2901ProjectionD11Device69_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_upper2901ProjectionD11Device69_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem cMF_upper2901ProjectionD11Device69_right : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_upper2901ProjectionD11Device69_right : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device69_right : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_upper2901ProjectionD11Device69_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device69_right : buildRInf 1 54 200 1 = rIL_upper2901ProjectionD11Device69_right := by decide +kernel
private theorem upper2901ProjectionD11Device69_right_0 : pluckerChunk 45 13 13 5 58 1 7 cML_upper2901ProjectionD11Device69_right rIL_upper2901ProjectionD11Device69_right 54 26 45 0 0 = (31878, 196574) := by decide +kernel
private theorem upper2901ProjectionD11Device69_right_1 : pluckerChunk 45 13 13 5 58 1 7 cML_upper2901ProjectionD11Device69_right rIL_upper2901ProjectionD11Device69_right 54 26 19 31878 196574 = (49640, 598663) := by decide +kernel
private theorem upper2901ProjectionD11Device69_right_2 : pluckerChunk 45 13 13 5 58 1 7 cML_upper2901ProjectionD11Device69_right rIL_upper2901ProjectionD11Device69_right 54 19 0 49640 598663 = (49719, 601944) := by decide +kernel
private theorem upper2901ProjectionD11Device69_right : pluckerUGFast 45 13 13 5 58 1 = (49719, 601944) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device69_right root_upper2901ProjectionD11Device69_right cm_upper2901ProjectionD11Device69_right rl_upper2901ProjectionD11Device69_right
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device69_right_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device69_right_1]
  exact upper2901ProjectionD11Device69_right_2
private def cML_upper2901ProjectionD11Device69_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_upper2901ProjectionD11Device69_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_upper2901ProjectionD11Device69_left : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_upper2901ProjectionD11Device69_left : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device69_left : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_upper2901ProjectionD11Device69_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device69_left : buildRInf 0 54 200 1 = rIL_upper2901ProjectionD11Device69_left := by decide +kernel
private theorem upper2901ProjectionD11Device69_left_0 : pluckerChunk 45 13 13 5 58 0 7 cML_upper2901ProjectionD11Device69_left rIL_upper2901ProjectionD11Device69_left 54 26 45 0 0 = (33396, 156656) := by decide +kernel
private theorem upper2901ProjectionD11Device69_left_1 : pluckerChunk 45 13 13 5 58 0 7 cML_upper2901ProjectionD11Device69_left rIL_upper2901ProjectionD11Device69_left 54 26 19 33396 156656 = (54302, 592623) := by decide +kernel
private theorem upper2901ProjectionD11Device69_left_2 : pluckerChunk 45 13 13 5 58 0 7 cML_upper2901ProjectionD11Device69_left rIL_upper2901ProjectionD11Device69_left 54 19 0 54302 592623 = (54628, 605457) := by decide +kernel
private theorem upper2901ProjectionD11Device69_left : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device69_left root_upper2901ProjectionD11Device69_left cm_upper2901ProjectionD11Device69_left rl_upper2901ProjectionD11Device69_left
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device69_left_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device69_left_1]
  exact upper2901ProjectionD11Device69_left_2
theorem upper2901ProjectionD11Device69_ok : proved 2901 3100 upper2901ProjectionD11Device69 := by
  change skewCheck 2901 3100 319 0 ⟨33,45,13,13,5,1,82⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device69_count upper2901ProjectionD11Device69_rank upper2901ProjectionD11Device69_left upper2901ProjectionD11Device69_right (by decide +kernel)

def upper2901ProjectionD11Device70 : Device := ⟨⟨35,48,13,13,4,0,64⟩, 319, 0⟩
private theorem upper2901ProjectionD11Device70_count : triStatsFast 48 13 13 4 = (2125, 57650, 16700) := by decide +kernel
private theorem upper2901ProjectionD11Device70_rank_0 : triRankChunk 35 13 13 4 49 0 0 = 22450 := by decide +kernel
private theorem upper2901ProjectionD11Device70_rank : triRankFastB 35 48 13 13 4 = 22450 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device70_rank_0
private def cML_upper2901ProjectionD11Device70_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 44, 47, 49]
private def rIL_upper2901ProjectionD11Device70_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_upper2901ProjectionD11Device70_right : cFastB 13 13 4 61 13 13 = 50 := by decide +kernel
private theorem root_upper2901ProjectionD11Device70_right : Nat.sqrt 50 = 7 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device70_right : buildCMid 13 13 4 61 (nmin (48 + 1) 13) 0 = cML_upper2901ProjectionD11Device70_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device70_right : buildRInf 0 50 200 1 = rIL_upper2901ProjectionD11Device70_right := by decide +kernel
private theorem upper2901ProjectionD11Device70_right_0 : pluckerChunk 48 13 13 4 61 0 7 cML_upper2901ProjectionD11Device70_right rIL_upper2901ProjectionD11Device70_right 50 26 48 0 0 = (33909, 165766) := by decide +kernel
private theorem upper2901ProjectionD11Device70_right_1 : pluckerChunk 48 13 13 4 61 0 7 cML_upper2901ProjectionD11Device70_right rIL_upper2901ProjectionD11Device70_right 50 26 22 33909 165766 = (56618, 660768) := by decide +kernel
private theorem upper2901ProjectionD11Device70_right_2 : pluckerChunk 48 13 13 4 61 0 7 cML_upper2901ProjectionD11Device70_right rIL_upper2901ProjectionD11Device70_right 50 22 0 56618 660768 = (57373, 691329) := by decide +kernel
private theorem upper2901ProjectionD11Device70_right : pluckerUGFast 48 13 13 4 61 0 = (57373, 691329) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device70_right root_upper2901ProjectionD11Device70_right cm_upper2901ProjectionD11Device70_right rl_upper2901ProjectionD11Device70_right
  rw [show 13 + 61 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device70_right_0]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device70_right_1]
  exact upper2901ProjectionD11Device70_right_2
private def cML_upper2901ProjectionD11Device70_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 44, 47, 49]
private def rIL_upper2901ProjectionD11Device70_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_upper2901ProjectionD11Device70_left : cFastB 13 13 4 61 13 13 = 50 := by decide +kernel
private theorem root_upper2901ProjectionD11Device70_left : Nat.sqrt 50 = 7 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device70_left : buildCMid 13 13 4 61 (nmin (48 + 1) 13) 0 = cML_upper2901ProjectionD11Device70_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device70_left : buildRInf 0 50 200 1 = rIL_upper2901ProjectionD11Device70_left := by decide +kernel
private theorem upper2901ProjectionD11Device70_left_0 : pluckerChunk 48 13 13 4 61 0 7 cML_upper2901ProjectionD11Device70_left rIL_upper2901ProjectionD11Device70_left 50 26 48 0 0 = (33909, 165766) := by decide +kernel
private theorem upper2901ProjectionD11Device70_left_1 : pluckerChunk 48 13 13 4 61 0 7 cML_upper2901ProjectionD11Device70_left rIL_upper2901ProjectionD11Device70_left 50 26 22 33909 165766 = (56618, 660768) := by decide +kernel
private theorem upper2901ProjectionD11Device70_left_2 : pluckerChunk 48 13 13 4 61 0 7 cML_upper2901ProjectionD11Device70_left rIL_upper2901ProjectionD11Device70_left 50 22 0 56618 660768 = (57373, 691329) := by decide +kernel
private theorem upper2901ProjectionD11Device70_left : pluckerUGFast 48 13 13 4 61 0 = (57373, 691329) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device70_left root_upper2901ProjectionD11Device70_left cm_upper2901ProjectionD11Device70_left rl_upper2901ProjectionD11Device70_left
  rw [show 13 + 61 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device70_left_0]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device70_left_1]
  exact upper2901ProjectionD11Device70_left_2
theorem upper2901ProjectionD11Device70_ok : proved 2901 3100 upper2901ProjectionD11Device70 := by
  change skewCheck 2901 3100 319 0 ⟨35,48,13,13,4,0,64⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device70_count upper2901ProjectionD11Device70_rank upper2901ProjectionD11Device70_left upper2901ProjectionD11Device70_right (by decide +kernel)

def upper2901ProjectionD11Device71 : Device := ⟨⟨30,41,11,11,4,0,97⟩, 319, 0⟩
private theorem upper2901ProjectionD11Device71_count : triStatsFast 41 11 11 4 = (1460, 33800, 9930) := by decide +kernel
private theorem upper2901ProjectionD11Device71_rank_0 : triRankChunk 30 11 11 4 42 0 0 = 13330 := by decide +kernel
private theorem upper2901ProjectionD11Device71_rank : triRankFastB 30 41 11 11 4 = 13330 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device71_rank_0
private def cML_upper2901ProjectionD11Device71_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_upper2901ProjectionD11Device71_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_upper2901ProjectionD11Device71_right : cFastB 11 11 4 52 11 11 = 40 := by decide +kernel
private theorem root_upper2901ProjectionD11Device71_right : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device71_right : buildCMid 11 11 4 52 (nmin (41 + 1) 11) 0 = cML_upper2901ProjectionD11Device71_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device71_right : buildRInf 0 40 200 1 = rIL_upper2901ProjectionD11Device71_right := by decide +kernel
private theorem upper2901ProjectionD11Device71_right_0 : pluckerChunk 41 11 11 4 52 0 6 cML_upper2901ProjectionD11Device71_right rIL_upper2901ProjectionD11Device71_right 40 26 37 0 0 = (23491, 127342) := by decide +kernel
private theorem upper2901ProjectionD11Device71_right_1 : pluckerChunk 41 11 11 4 52 0 6 cML_upper2901ProjectionD11Device71_right rIL_upper2901ProjectionD11Device71_right 40 26 11 23491 127342 = (33765, 350227) := by decide +kernel
private theorem upper2901ProjectionD11Device71_right_2 : pluckerChunk 41 11 11 4 52 0 6 cML_upper2901ProjectionD11Device71_right rIL_upper2901ProjectionD11Device71_right 40 11 0 33765 350227 = (33765, 350227) := by decide +kernel
private theorem upper2901ProjectionD11Device71_right : pluckerUGFast 41 11 11 4 52 0 = (33765, 350227) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device71_right root_upper2901ProjectionD11Device71_right cm_upper2901ProjectionD11Device71_right rl_upper2901ProjectionD11Device71_right
  rw [show 11 + 52 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device71_right_0]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device71_right_1]
  exact upper2901ProjectionD11Device71_right_2
private def cML_upper2901ProjectionD11Device71_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_upper2901ProjectionD11Device71_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_upper2901ProjectionD11Device71_left : cFastB 11 11 4 52 11 11 = 40 := by decide +kernel
private theorem root_upper2901ProjectionD11Device71_left : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device71_left : buildCMid 11 11 4 52 (nmin (41 + 1) 11) 0 = cML_upper2901ProjectionD11Device71_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device71_left : buildRInf 0 40 200 1 = rIL_upper2901ProjectionD11Device71_left := by decide +kernel
private theorem upper2901ProjectionD11Device71_left_0 : pluckerChunk 41 11 11 4 52 0 6 cML_upper2901ProjectionD11Device71_left rIL_upper2901ProjectionD11Device71_left 40 26 37 0 0 = (23491, 127342) := by decide +kernel
private theorem upper2901ProjectionD11Device71_left_1 : pluckerChunk 41 11 11 4 52 0 6 cML_upper2901ProjectionD11Device71_left rIL_upper2901ProjectionD11Device71_left 40 26 11 23491 127342 = (33765, 350227) := by decide +kernel
private theorem upper2901ProjectionD11Device71_left_2 : pluckerChunk 41 11 11 4 52 0 6 cML_upper2901ProjectionD11Device71_left rIL_upper2901ProjectionD11Device71_left 40 11 0 33765 350227 = (33765, 350227) := by decide +kernel
private theorem upper2901ProjectionD11Device71_left : pluckerUGFast 41 11 11 4 52 0 = (33765, 350227) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device71_left root_upper2901ProjectionD11Device71_left cm_upper2901ProjectionD11Device71_left rl_upper2901ProjectionD11Device71_left
  rw [show 11 + 52 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device71_left_0]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device71_left_1]
  exact upper2901ProjectionD11Device71_left_2
theorem upper2901ProjectionD11Device71_ok : proved 2901 3100 upper2901ProjectionD11Device71 := by
  change skewCheck 2901 3100 319 0 ⟨30,41,11,11,4,0,97⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device71_count upper2901ProjectionD11Device71_rank upper2901ProjectionD11Device71_left upper2901ProjectionD11Device71_right (by decide +kernel)

def upper2901ProjectionD11Device72 : Device := ⟨⟨27,37,10,10,4,0,283⟩, 319, 0⟩
private theorem upper2901ProjectionD11Device72_count : triStatsFast 37 10 10 4 = (1155, 24150, 7215) := by decide +kernel
private theorem upper2901ProjectionD11Device72_rank_0 : triRankChunk 27 10 10 4 38 0 0 = 9470 := by decide +kernel
private theorem upper2901ProjectionD11Device72_rank : triRankFastB 27 37 10 10 4 = 9470 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device72_rank_0
private def cML_upper2901ProjectionD11Device72_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 29, 32, 34]
private def rIL_upper2901ProjectionD11Device72_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem cMF_upper2901ProjectionD11Device72_right : cFastB 10 10 4 47 10 10 = 35 := by decide +kernel
private theorem root_upper2901ProjectionD11Device72_right : Nat.sqrt 35 = 5 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device72_right : buildCMid 10 10 4 47 (nmin (37 + 1) 10) 0 = cML_upper2901ProjectionD11Device72_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device72_right : buildRInf 0 35 200 1 = rIL_upper2901ProjectionD11Device72_right := by decide +kernel
private theorem upper2901ProjectionD11Device72_right_0 : pluckerChunk 37 10 10 4 47 0 5 cML_upper2901ProjectionD11Device72_right rIL_upper2901ProjectionD11Device72_right 35 26 31 0 0 = (18395, 104737) := by decide +kernel
private theorem upper2901ProjectionD11Device72_right_1 : pluckerChunk 37 10 10 4 47 0 5 cML_upper2901ProjectionD11Device72_right rIL_upper2901ProjectionD11Device72_right 35 26 5 18395 104737 = (24150, 226866) := by decide +kernel
private theorem upper2901ProjectionD11Device72_right_2 : pluckerChunk 37 10 10 4 47 0 5 cML_upper2901ProjectionD11Device72_right rIL_upper2901ProjectionD11Device72_right 35 5 0 24150 226866 = (24150, 226866) := by decide +kernel
private theorem upper2901ProjectionD11Device72_right : pluckerUGFast 37 10 10 4 47 0 = (24150, 226866) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device72_right root_upper2901ProjectionD11Device72_right cm_upper2901ProjectionD11Device72_right rl_upper2901ProjectionD11Device72_right
  rw [show 10 + 47 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device72_right_0]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device72_right_1]
  exact upper2901ProjectionD11Device72_right_2
private def cML_upper2901ProjectionD11Device72_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 29, 32, 34]
private def rIL_upper2901ProjectionD11Device72_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem cMF_upper2901ProjectionD11Device72_left : cFastB 10 10 4 47 10 10 = 35 := by decide +kernel
private theorem root_upper2901ProjectionD11Device72_left : Nat.sqrt 35 = 5 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device72_left : buildCMid 10 10 4 47 (nmin (37 + 1) 10) 0 = cML_upper2901ProjectionD11Device72_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device72_left : buildRInf 0 35 200 1 = rIL_upper2901ProjectionD11Device72_left := by decide +kernel
private theorem upper2901ProjectionD11Device72_left_0 : pluckerChunk 37 10 10 4 47 0 5 cML_upper2901ProjectionD11Device72_left rIL_upper2901ProjectionD11Device72_left 35 26 31 0 0 = (18395, 104737) := by decide +kernel
private theorem upper2901ProjectionD11Device72_left_1 : pluckerChunk 37 10 10 4 47 0 5 cML_upper2901ProjectionD11Device72_left rIL_upper2901ProjectionD11Device72_left 35 26 5 18395 104737 = (24150, 226866) := by decide +kernel
private theorem upper2901ProjectionD11Device72_left_2 : pluckerChunk 37 10 10 4 47 0 5 cML_upper2901ProjectionD11Device72_left rIL_upper2901ProjectionD11Device72_left 35 5 0 24150 226866 = (24150, 226866) := by decide +kernel
private theorem upper2901ProjectionD11Device72_left : pluckerUGFast 37 10 10 4 47 0 = (24150, 226866) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device72_left root_upper2901ProjectionD11Device72_left cm_upper2901ProjectionD11Device72_left rl_upper2901ProjectionD11Device72_left
  rw [show 10 + 47 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device72_left_0]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device72_left_1]
  exact upper2901ProjectionD11Device72_left_2
theorem upper2901ProjectionD11Device72_ok : proved 2901 3100 upper2901ProjectionD11Device72 := by
  change skewCheck 2901 3100 319 0 ⟨27,37,10,10,4,0,283⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device72_count upper2901ProjectionD11Device72_rank upper2901ProjectionD11Device72_left upper2901ProjectionD11Device72_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece11

section BundlePiece12

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper2901ProjectionD11Device73 : Device := ⟨⟨42,57,17,17,7,3,60⟩, 319, 0⟩
private theorem upper2901ProjectionD11Device73_count : triStatsFast 57 17 17 7 = (4356, 141988, 46772) := by decide +kernel
private theorem upper2901ProjectionD11Device73_rank_0 : triRankChunk 42 17 17 7 58 0 0 = 54795 := by decide +kernel
private theorem upper2901ProjectionD11Device73_rank : triRankFastB 42 57 17 17 7 = 54795 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device73_rank_0
private def cML_upper2901ProjectionD11Device73_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_upper2901ProjectionD11Device73_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82]
private theorem cMF_upper2901ProjectionD11Device73_right : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem root_upper2901ProjectionD11Device73_right : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device73_right : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_upper2901ProjectionD11Device73_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device73_right : buildRInf 3 88 200 1 = rIL_upper2901ProjectionD11Device73_right := by decide +kernel
private theorem upper2901ProjectionD11Device73_right_0 : pluckerChunk 57 17 17 7 74 3 9 cML_upper2901ProjectionD11Device73_right rIL_upper2901ProjectionD11Device73_right 88 26 65 0 0 = (56670, 413289) := by decide +kernel
private theorem upper2901ProjectionD11Device73_right_1 : pluckerChunk 57 17 17 7 74 3 9 cML_upper2901ProjectionD11Device73_right rIL_upper2901ProjectionD11Device73_right 88 26 39 56670 413289 = (110152, 1685339) := by decide +kernel
private theorem upper2901ProjectionD11Device73_right_2 : pluckerChunk 57 17 17 7 74 3 9 cML_upper2901ProjectionD11Device73_right rIL_upper2901ProjectionD11Device73_right 88 26 13 110152 1685339 = (115402, 1913895) := by decide +kernel
private theorem upper2901ProjectionD11Device73_right_3 : pluckerChunk 57 17 17 7 74 3 9 cML_upper2901ProjectionD11Device73_right rIL_upper2901ProjectionD11Device73_right 88 13 0 115402 1913895 = (115402, 1913895) := by decide +kernel
private theorem upper2901ProjectionD11Device73_right : pluckerUGFast 57 17 17 7 74 3 = (115402, 1913895) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device73_right root_upper2901ProjectionD11Device73_right cm_upper2901ProjectionD11Device73_right rl_upper2901ProjectionD11Device73_right
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device73_right_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device73_right_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device73_right_2]
  exact upper2901ProjectionD11Device73_right_3
private def cML_upper2901ProjectionD11Device73_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_upper2901ProjectionD11Device73_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_upper2901ProjectionD11Device73_left : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem root_upper2901ProjectionD11Device73_left : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device73_left : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_upper2901ProjectionD11Device73_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device73_left : buildRInf 0 88 200 1 = rIL_upper2901ProjectionD11Device73_left := by decide +kernel
private theorem upper2901ProjectionD11Device73_left_0 : pluckerChunk 57 17 17 7 74 0 9 cML_upper2901ProjectionD11Device73_left rIL_upper2901ProjectionD11Device73_left 88 26 65 0 0 = (61622, 224013) := by decide +kernel
private theorem upper2901ProjectionD11Device73_left_1 : pluckerChunk 57 17 17 7 74 0 9 cML_upper2901ProjectionD11Device73_left rIL_upper2901ProjectionD11Device73_left 88 26 39 61622 224013 = (129066, 1444024) := by decide +kernel
private theorem upper2901ProjectionD11Device73_left_2 : pluckerChunk 57 17 17 7 74 0 9 cML_upper2901ProjectionD11Device73_left rIL_upper2901ProjectionD11Device73_left 88 26 13 129066 1444024 = (141940, 1945571) := by decide +kernel
private theorem upper2901ProjectionD11Device73_left_3 : pluckerChunk 57 17 17 7 74 0 9 cML_upper2901ProjectionD11Device73_left rIL_upper2901ProjectionD11Device73_left 88 13 0 141940 1945571 = (141940, 1945571) := by decide +kernel
private theorem upper2901ProjectionD11Device73_left : pluckerUGFast 57 17 17 7 74 0 = (141940, 1945571) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device73_left root_upper2901ProjectionD11Device73_left cm_upper2901ProjectionD11Device73_left rl_upper2901ProjectionD11Device73_left
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device73_left_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device73_left_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device73_left_2]
  exact upper2901ProjectionD11Device73_left_3
theorem upper2901ProjectionD11Device73_ok : proved 2901 3100 upper2901ProjectionD11Device73 := by
  change skewCheck 2901 3100 319 0 ⟨42,57,17,17,7,3,60⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device73_count upper2901ProjectionD11Device73_rank upper2901ProjectionD11Device73_left upper2901ProjectionD11Device73_right (by decide +kernel)

def upper2901ProjectionD11Device74 : Device := ⟨⟨43,59,17,17,6,7,210⟩, 319, 0⟩
private theorem upper2901ProjectionD11Device74_count : triStatsFast 59 17 17 6 = (4326, 145334, 45528) := by decide +kernel
private theorem upper2901ProjectionD11Device74_rank_0 : triRankChunk 43 17 17 6 60 0 0 = 55258 := by decide +kernel
private theorem upper2901ProjectionD11Device74_rank : triRankFastB 43 59 17 17 6 = 55258 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device74_rank_0
private def cML_upper2901ProjectionD11Device74_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_upper2901ProjectionD11Device74_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72]
private theorem cMF_upper2901ProjectionD11Device74_right : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_upper2901ProjectionD11Device74_right : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device74_right : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_upper2901ProjectionD11Device74_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device74_right : buildRInf 7 84 200 1 = rIL_upper2901ProjectionD11Device74_right := by decide +kernel
private theorem upper2901ProjectionD11Device74_right_0 : pluckerChunk 59 17 17 6 76 7 9 cML_upper2901ProjectionD11Device74_right rIL_upper2901ProjectionD11Device74_right 84 26 67 0 0 = (51706, 606838) := by decide +kernel
private theorem upper2901ProjectionD11Device74_right_1 : pluckerChunk 59 17 17 6 76 7 9 cML_upper2901ProjectionD11Device74_right rIL_upper2901ProjectionD11Device74_right 84 26 41 51706 606838 = (95594, 1872284) := by decide +kernel
private theorem upper2901ProjectionD11Device74_right_2 : pluckerChunk 59 17 17 6 76 7 9 cML_upper2901ProjectionD11Device74_right rIL_upper2901ProjectionD11Device74_right 84 26 15 95594 1872284 = (97978, 1987541) := by decide +kernel
private theorem upper2901ProjectionD11Device74_right_3 : pluckerChunk 59 17 17 6 76 7 9 cML_upper2901ProjectionD11Device74_right rIL_upper2901ProjectionD11Device74_right 84 15 0 97978 1987541 = (97978, 1987541) := by decide +kernel
private theorem upper2901ProjectionD11Device74_right : pluckerUGFast 59 17 17 6 76 7 = (97978, 1987541) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device74_right root_upper2901ProjectionD11Device74_right cm_upper2901ProjectionD11Device74_right rl_upper2901ProjectionD11Device74_right
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device74_right_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device74_right_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device74_right_2]
  exact upper2901ProjectionD11Device74_right_3
private def cML_upper2901ProjectionD11Device74_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_upper2901ProjectionD11Device74_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_upper2901ProjectionD11Device74_left : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_upper2901ProjectionD11Device74_left : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device74_left : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_upper2901ProjectionD11Device74_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device74_left : buildRInf 0 84 200 1 = rIL_upper2901ProjectionD11Device74_left := by decide +kernel
private theorem upper2901ProjectionD11Device74_left_0 : pluckerChunk 59 17 17 6 76 0 9 cML_upper2901ProjectionD11Device74_left rIL_upper2901ProjectionD11Device74_left 84 26 67 0 0 = (62104, 232448) := by decide +kernel
private theorem upper2901ProjectionD11Device74_left_1 : pluckerChunk 59 17 17 6 76 0 9 cML_upper2901ProjectionD11Device74_left rIL_upper2901ProjectionD11Device74_left 84 26 41 62104 232448 = (130234, 1492977) := by decide +kernel
private theorem upper2901ProjectionD11Device74_left_2 : pluckerChunk 59 17 17 6 76 0 9 cML_upper2901ProjectionD11Device74_left rIL_upper2901ProjectionD11Device74_left 84 26 15 130234 1492977 = (144994, 2080789) := by decide +kernel
private theorem upper2901ProjectionD11Device74_left_3 : pluckerChunk 59 17 17 6 76 0 9 cML_upper2901ProjectionD11Device74_left rIL_upper2901ProjectionD11Device74_left 84 15 0 144994 2080789 = (144994, 2080789) := by decide +kernel
private theorem upper2901ProjectionD11Device74_left : pluckerUGFast 59 17 17 6 76 0 = (144994, 2080789) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device74_left root_upper2901ProjectionD11Device74_left cm_upper2901ProjectionD11Device74_left rl_upper2901ProjectionD11Device74_left
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device74_left_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device74_left_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device74_left_2]
  exact upper2901ProjectionD11Device74_left_3
theorem upper2901ProjectionD11Device74_ok : proved 2901 3100 upper2901ProjectionD11Device74 := by
  change skewCheck 2901 3100 319 0 ⟨43,59,17,17,6,7,210⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device74_count upper2901ProjectionD11Device74_rank upper2901ProjectionD11Device74_left upper2901ProjectionD11Device74_right (by decide +kernel)

def upper2901ProjectionD11Device75 : Device := ⟨⟨33,45,13,13,5,0,49⟩, 319, 0⟩
private theorem upper2901ProjectionD11Device75_count : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel
private theorem upper2901ProjectionD11Device75_rank_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
private theorem upper2901ProjectionD11Device75_rank : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device75_rank_0
private def cML_upper2901ProjectionD11Device75_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_upper2901ProjectionD11Device75_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_upper2901ProjectionD11Device75_right : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_upper2901ProjectionD11Device75_right : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device75_right : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_upper2901ProjectionD11Device75_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device75_right : buildRInf 0 54 200 1 = rIL_upper2901ProjectionD11Device75_right := by decide +kernel
private theorem upper2901ProjectionD11Device75_right_0 : pluckerChunk 45 13 13 5 58 0 7 cML_upper2901ProjectionD11Device75_right rIL_upper2901ProjectionD11Device75_right 54 26 45 0 0 = (33396, 156656) := by decide +kernel
private theorem upper2901ProjectionD11Device75_right_1 : pluckerChunk 45 13 13 5 58 0 7 cML_upper2901ProjectionD11Device75_right rIL_upper2901ProjectionD11Device75_right 54 26 19 33396 156656 = (54302, 592623) := by decide +kernel
private theorem upper2901ProjectionD11Device75_right_2 : pluckerChunk 45 13 13 5 58 0 7 cML_upper2901ProjectionD11Device75_right rIL_upper2901ProjectionD11Device75_right 54 19 0 54302 592623 = (54628, 605457) := by decide +kernel
private theorem upper2901ProjectionD11Device75_right : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device75_right root_upper2901ProjectionD11Device75_right cm_upper2901ProjectionD11Device75_right rl_upper2901ProjectionD11Device75_right
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device75_right_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device75_right_1]
  exact upper2901ProjectionD11Device75_right_2
private def cML_upper2901ProjectionD11Device75_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_upper2901ProjectionD11Device75_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_upper2901ProjectionD11Device75_left : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_upper2901ProjectionD11Device75_left : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device75_left : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_upper2901ProjectionD11Device75_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device75_left : buildRInf 0 54 200 1 = rIL_upper2901ProjectionD11Device75_left := by decide +kernel
private theorem upper2901ProjectionD11Device75_left_0 : pluckerChunk 45 13 13 5 58 0 7 cML_upper2901ProjectionD11Device75_left rIL_upper2901ProjectionD11Device75_left 54 26 45 0 0 = (33396, 156656) := by decide +kernel
private theorem upper2901ProjectionD11Device75_left_1 : pluckerChunk 45 13 13 5 58 0 7 cML_upper2901ProjectionD11Device75_left rIL_upper2901ProjectionD11Device75_left 54 26 19 33396 156656 = (54302, 592623) := by decide +kernel
private theorem upper2901ProjectionD11Device75_left_2 : pluckerChunk 45 13 13 5 58 0 7 cML_upper2901ProjectionD11Device75_left rIL_upper2901ProjectionD11Device75_left 54 19 0 54302 592623 = (54628, 605457) := by decide +kernel
private theorem upper2901ProjectionD11Device75_left : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device75_left root_upper2901ProjectionD11Device75_left cm_upper2901ProjectionD11Device75_left rl_upper2901ProjectionD11Device75_left
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device75_left_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device75_left_1]
  exact upper2901ProjectionD11Device75_left_2
theorem upper2901ProjectionD11Device75_ok : proved 2901 3100 upper2901ProjectionD11Device75 := by
  change skewCheck 2901 3100 319 0 ⟨33,45,13,13,5,0,49⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device75_count upper2901ProjectionD11Device75_rank upper2901ProjectionD11Device75_left upper2901ProjectionD11Device75_right (by decide +kernel)

def upper2901ProjectionD11Device76 : Device := ⟨⟨37,51,14,14,5,4,348⟩, 319, 0⟩
private theorem upper2901ProjectionD11Device76_count : triStatsFast 51 14 14 5 = (2700, 77965, 23405) := by decide +kernel
private theorem upper2901ProjectionD11Device76_rank_0 : triRankChunk 37 14 14 5 52 0 0 = 29820 := by decide +kernel
private theorem upper2901ProjectionD11Device76_rank : triRankFastB 37 51 14 14 5 = 29820 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD11Device76_rank_0
private def cML_upper2901ProjectionD11Device76_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_upper2901ProjectionD11Device76_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51]
private theorem cMF_upper2901ProjectionD11Device76_right : cFastB 14 14 5 65 14 14 = 60 := by decide +kernel
private theorem root_upper2901ProjectionD11Device76_right : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device76_right : buildCMid 14 14 5 65 (nmin (51 + 1) 14) 0 = cML_upper2901ProjectionD11Device76_right := by decide +kernel
private theorem rl_upper2901ProjectionD11Device76_right : buildRInf 4 60 200 1 = rIL_upper2901ProjectionD11Device76_right := by decide +kernel
private theorem upper2901ProjectionD11Device76_right_0 : pluckerChunk 51 14 14 5 65 4 7 cML_upper2901ProjectionD11Device76_right rIL_upper2901ProjectionD11Device76_right 60 26 53 0 0 = (36516, 349728) := by decide +kernel
private theorem upper2901ProjectionD11Device76_right_1 : pluckerChunk 51 14 14 5 65 4 7 cML_upper2901ProjectionD11Device76_right rIL_upper2901ProjectionD11Device76_right 60 26 27 36516 349728 = (58785, 951138) := by decide +kernel
private theorem upper2901ProjectionD11Device76_right_2 : pluckerChunk 51 14 14 5 65 4 7 cML_upper2901ProjectionD11Device76_right rIL_upper2901ProjectionD11Device76_right 60 26 1 58785 951138 = (58961, 959299) := by decide +kernel
private theorem upper2901ProjectionD11Device76_right_3 : pluckerChunk 51 14 14 5 65 4 7 cML_upper2901ProjectionD11Device76_right rIL_upper2901ProjectionD11Device76_right 60 1 0 58961 959299 = (58961, 959299) := by decide +kernel
private theorem upper2901ProjectionD11Device76_right : pluckerUGFast 51 14 14 5 65 4 = (58961, 959299) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device76_right root_upper2901ProjectionD11Device76_right cm_upper2901ProjectionD11Device76_right rl_upper2901ProjectionD11Device76_right
  rw [show 14 + 65 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device76_right_0]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device76_right_1]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device76_right_2]
  exact upper2901ProjectionD11Device76_right_3
private def cML_upper2901ProjectionD11Device76_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_upper2901ProjectionD11Device76_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_upper2901ProjectionD11Device76_left : cFastB 14 14 5 65 14 14 = 60 := by decide +kernel
private theorem root_upper2901ProjectionD11Device76_left : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_upper2901ProjectionD11Device76_left : buildCMid 14 14 5 65 (nmin (51 + 1) 14) 0 = cML_upper2901ProjectionD11Device76_left := by decide +kernel
private theorem rl_upper2901ProjectionD11Device76_left : buildRInf 0 60 200 1 = rIL_upper2901ProjectionD11Device76_left := by decide +kernel
private theorem upper2901ProjectionD11Device76_left_0 : pluckerChunk 51 14 14 5 65 0 7 cML_upper2901ProjectionD11Device76_left rIL_upper2901ProjectionD11Device76_left 60 26 53 0 0 = (42013, 187376) := by decide +kernel
private theorem upper2901ProjectionD11Device76_left_1 : pluckerChunk 51 14 14 5 65 0 7 cML_upper2901ProjectionD11Device76_left rIL_upper2901ProjectionD11Device76_left 60 26 27 42013 187376 = (75344, 885633) := by decide +kernel
private theorem upper2901ProjectionD11Device76_left_2 : pluckerChunk 51 14 14 5 65 0 7 cML_upper2901ProjectionD11Device76_left rIL_upper2901ProjectionD11Device76_left 60 26 1 75344 885633 = (77836, 985527) := by decide +kernel
private theorem upper2901ProjectionD11Device76_left_3 : pluckerChunk 51 14 14 5 65 0 7 cML_upper2901ProjectionD11Device76_left rIL_upper2901ProjectionD11Device76_left 60 1 0 77836 985527 = (77836, 985527) := by decide +kernel
private theorem upper2901ProjectionD11Device76_left : pluckerUGFast 51 14 14 5 65 0 = (77836, 985527) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD11Device76_left root_upper2901ProjectionD11Device76_left cm_upper2901ProjectionD11Device76_left rl_upper2901ProjectionD11Device76_left
  rw [show 14 + 65 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device76_left_0]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device76_left_1]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD11Device76_left_2]
  exact upper2901ProjectionD11Device76_left_3
theorem upper2901ProjectionD11Device76_ok : proved 2901 3100 upper2901ProjectionD11Device76 := by
  change skewCheck 2901 3100 319 0 ⟨37,51,14,14,5,4,348⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD11Device76_count upper2901ProjectionD11Device76_rank upper2901ProjectionD11Device76_left upper2901ProjectionD11Device76_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece12
