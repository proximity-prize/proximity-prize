import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows8
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP5_57 : Device := ⟨⟨60,82,24,24,9,16,283⟩, 187, 0⟩
private theorem refitP5_57_stats : triStatsFast 82 24 24 9 = (11360, 531560, 171005) := by decide +kernel
private theorem refitP5_57_rank_0 : triRankChunk 60 24 24 9 70 13 0 = 179054 := by decide +kernel
private theorem refitP5_57_rank_1 : triRankChunk 60 24 24 9 13 0 179054 = 201774 := by decide +kernel
private theorem refitP5_57_rank : triRankFastB 60 82 24 24 9 = 201774 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, refitP5_57_rank_0]
  exact refitP5_57_rank_1
private def cML_refitP5_57_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_refitP5_57_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem cMF_refitP5_57_v : cFastB 24 24 9 106 24 24 = 160 := by decide +kernel
private theorem root_refitP5_57_v : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_refitP5_57_v : buildCMid 24 24 9 106 (nmin (82 + 1) 24) 0 = cML_refitP5_57_v := by decide +kernel
private theorem rl_refitP5_57_v : buildRInf 16 160 200 1 = rIL_refitP5_57_v := by decide +kernel
private theorem refitP5_57_v_0 : pluckerChunk 82 24 24 9 106 16 12 cML_refitP5_57_v rIL_refitP5_57_v 160 26 104 0 0 = (92352, 1757921) := by decide +kernel
private theorem refitP5_57_v_1 : pluckerChunk 82 24 24 9 106 16 12 cML_refitP5_57_v rIL_refitP5_57_v 160 26 78 92352 1757921 = (245154, 6796201) := by decide +kernel
private theorem refitP5_57_v_2 : pluckerChunk 82 24 24 9 106 16 12 cML_refitP5_57_v rIL_refitP5_57_v 160 26 52 245154 6796201 = (291092, 9376271) := by decide +kernel
private theorem refitP5_57_v_3 : pluckerChunk 82 24 24 9 106 16 12 cML_refitP5_57_v rIL_refitP5_57_v 160 26 26 291092 9376271 = (291151, 9380912) := by decide +kernel
private theorem refitP5_57_v_4 : pluckerChunk 82 24 24 9 106 16 12 cML_refitP5_57_v rIL_refitP5_57_v 160 26 0 291151 9380912 = (291151, 9380912) := by decide +kernel
private theorem refitP5_57_v : pluckerUGFast 82 24 24 9 106 16 = (291151, 9380912) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_57_v root_refitP5_57_v cm_refitP5_57_v rl_refitP5_57_v
  rw [show 24 + 106 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, refitP5_57_v_0]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, refitP5_57_v_1]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, refitP5_57_v_2]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, refitP5_57_v_3]
  exact refitP5_57_v_4
private def cML_refitP5_57_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_refitP5_57_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156]
private theorem cMF_refitP5_57_u : cFastB 24 24 9 106 24 24 = 160 := by decide +kernel
private theorem root_refitP5_57_u : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_refitP5_57_u : buildCMid 24 24 9 106 (nmin (82 + 1) 24) 0 = cML_refitP5_57_u := by decide +kernel
private theorem rl_refitP5_57_u : buildRInf 0 160 200 1 = rIL_refitP5_57_u := by decide +kernel
private theorem refitP5_57_u_0 : pluckerChunk 82 24 24 9 106 0 12 cML_refitP5_57_u rIL_refitP5_57_u 160 26 104 0 0 = (119490, 349374) := by decide +kernel
private theorem refitP5_57_u_1 : pluckerChunk 82 24 24 9 106 0 12 cML_refitP5_57_u rIL_refitP5_57_u 160 26 78 119490 349374 = (359411, 3390102) := by decide +kernel
private theorem refitP5_57_u_2 : pluckerChunk 82 24 24 9 106 0 12 cML_refitP5_57_u rIL_refitP5_57_u 160 26 52 359411 3390102 = (496223, 8357350) := by decide +kernel
private theorem refitP5_57_u_3 : pluckerChunk 82 24 24 9 106 0 12 cML_refitP5_57_u rIL_refitP5_57_u 160 26 26 496223 8357350 = (530661, 10372930) := by decide +kernel
private theorem refitP5_57_u_4 : pluckerChunk 82 24 24 9 106 0 12 cML_refitP5_57_u rIL_refitP5_57_u 160 26 0 530661 10372930 = (530685, 10374846) := by decide +kernel
private theorem refitP5_57_u : pluckerUGFast 82 24 24 9 106 0 = (530685, 10374846) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_57_u root_refitP5_57_u cm_refitP5_57_u rl_refitP5_57_u
  rw [show 24 + 106 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, refitP5_57_u_0]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, refitP5_57_u_1]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, refitP5_57_u_2]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, refitP5_57_u_3]
  exact refitP5_57_u_4
theorem refitP5_57_checked2601_2900 : proved 2601 2900 refitP5_57 := by
  change skewCheck 2601 2900 187 0 ⟨60,82,24,24,9,16,283⟩ = true
  exact skewCheck_of_vals refitP5_57_stats refitP5_57_rank refitP5_57_u refitP5_57_v (by decide +kernel)

def refitP5_58 : Device := ⟨⟨153,209,65,65,27,92,319⟩, 699, 3⟩
private theorem refitP5_58_stats : triStatsFast 209 65 65 27 = (193830, 23300186, 8058022) := by decide +kernel
private theorem refitP5_58_rank_0 : triRankChunk 153 65 65 27 70 140 0 = 500551 := by decide +kernel
private theorem refitP5_58_rank_1 : triRankChunk 153 65 65 27 70 70 500551 = 4317049 := by decide +kernel
private theorem refitP5_58_rank_2 : triRankChunk 153 65 65 27 70 0 4317049 = 8608973 := by decide +kernel
private theorem refitP5_58_rank : triRankFastB 153 209 65 65 27 = 8608973 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 70 + 140 by decide, triRankChunk_add, Nat.zero_add, refitP5_58_rank_0]
  rw [show 140 = 70 + 70 by decide, triRankChunk_add, Nat.zero_add, refitP5_58_rank_1]
  exact refitP5_58_rank_2
private def cML_refitP5_58_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 714, 741, 767, 792, 816, 839, 861, 882, 902, 921, 939, 956, 972, 987, 1001, 1014, 1026, 1037, 1047, 1056, 1064, 1071, 1077, 1082, 1086, 1089, 1091]
private def rIL_refitP5_58_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_refitP5_58_v : cFastB 65 65 27 274 65 65 = 1092 := by decide +kernel
private theorem root_refitP5_58_v : Nat.sqrt 1092 = 33 := by decide +kernel
private theorem cm_refitP5_58_v : buildCMid 65 65 27 274 (nmin (209 + 1) 65) 0 = cML_refitP5_58_v := by decide +kernel
private theorem rl_refitP5_58_v : buildRInf 92 1092 200 1 = rIL_refitP5_58_v := by decide +kernel
private theorem refitP5_58_v_0 : pluckerChunk 209 65 65 27 274 92 33 cML_refitP5_58_v rIL_refitP5_58_v 1092 26 313 0 0 = (183050, 17360510) := by decide +kernel
private theorem refitP5_58_v_1 : pluckerChunk 209 65 65 27 274 92 33 cML_refitP5_58_v rIL_refitP5_58_v 1092 26 287 183050 17360510 = (1198350, 116345103) := by decide +kernel
private theorem refitP5_58_v_2 : pluckerChunk 209 65 65 27 274 92 33 cML_refitP5_58_v rIL_refitP5_58_v 1092 26 261 1198350 116345103 = (3154364, 318950727) := by decide +kernel
private theorem refitP5_58_v_3 : pluckerChunk 209 65 65 27 274 92 33 cML_refitP5_58_v rIL_refitP5_58_v 1092 26 235 3154364 318950727 = (4614654, 503018819) := by decide +kernel
private theorem refitP5_58_v_4 : pluckerChunk 209 65 65 27 274 92 33 cML_refitP5_58_v rIL_refitP5_58_v 1092 26 209 4614654 503018819 = (5338537, 613058775) := by decide +kernel
private theorem refitP5_58_v_5 : pluckerChunk 209 65 65 27 274 92 33 cML_refitP5_58_v rIL_refitP5_58_v 1092 26 183 5338537 613058775 = (5465248, 635504393) := by decide +kernel
private theorem refitP5_58_v_6 : pluckerChunk 209 65 65 27 274 92 33 cML_refitP5_58_v rIL_refitP5_58_v 1092 26 157 5465248 635504393 = (5465248, 635504393) := by decide +kernel
private theorem refitP5_58_v_7 : pluckerChunk 209 65 65 27 274 92 33 cML_refitP5_58_v rIL_refitP5_58_v 1092 26 131 5465248 635504393 = (5465248, 635504393) := by decide +kernel
private theorem refitP5_58_v_8 : pluckerChunk 209 65 65 27 274 92 33 cML_refitP5_58_v rIL_refitP5_58_v 1092 26 105 5465248 635504393 = (5465248, 635504393) := by decide +kernel
private theorem refitP5_58_v_9 : pluckerChunk 209 65 65 27 274 92 33 cML_refitP5_58_v rIL_refitP5_58_v 1092 26 79 5465248 635504393 = (5465248, 635504393) := by decide +kernel
private theorem refitP5_58_v_10 : pluckerChunk 209 65 65 27 274 92 33 cML_refitP5_58_v rIL_refitP5_58_v 1092 26 53 5465248 635504393 = (5465248, 635504393) := by decide +kernel
private theorem refitP5_58_v_11 : pluckerChunk 209 65 65 27 274 92 33 cML_refitP5_58_v rIL_refitP5_58_v 1092 26 27 5465248 635504393 = (5465248, 635504393) := by decide +kernel
private theorem refitP5_58_v_12 : pluckerChunk 209 65 65 27 274 92 33 cML_refitP5_58_v rIL_refitP5_58_v 1092 26 1 5465248 635504393 = (5465248, 635504393) := by decide +kernel
private theorem refitP5_58_v_13 : pluckerChunk 209 65 65 27 274 92 33 cML_refitP5_58_v rIL_refitP5_58_v 1092 1 0 5465248 635504393 = (5465248, 635504393) := by decide +kernel
private theorem refitP5_58_v : pluckerUGFast 209 65 65 27 274 92 = (5465248, 635504393) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_58_v root_refitP5_58_v cm_refitP5_58_v rl_refitP5_58_v
  rw [show 65 + 274 = 26 + 313 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_v_0]
  rw [show 313 = 26 + 287 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_v_1]
  rw [show 287 = 26 + 261 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_v_2]
  rw [show 261 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_v_3]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_v_4]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_v_5]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_v_6]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_v_7]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_v_8]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_v_9]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_v_10]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_v_11]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_v_12]
  exact refitP5_58_v_13
private def cML_refitP5_58_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 714, 741, 767, 792, 816, 839, 861, 882, 902, 921, 939, 956, 972, 987, 1001, 1014, 1026, 1037, 1047, 1056, 1064, 1071, 1077, 1082, 1086, 1089, 1091]
private def rIL_refitP5_58_u : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071]
private theorem cMF_refitP5_58_u : cFastB 65 65 27 274 65 65 = 1092 := by decide +kernel
private theorem root_refitP5_58_u : Nat.sqrt 1092 = 33 := by decide +kernel
private theorem cm_refitP5_58_u : buildCMid 65 65 27 274 (nmin (209 + 1) 65) 0 = cML_refitP5_58_u := by decide +kernel
private theorem rl_refitP5_58_u : buildRInf 3 1092 200 1 = rIL_refitP5_58_u := by decide +kernel
private theorem refitP5_58_u_0 : pluckerChunk 209 65 65 27 274 3 33 cML_refitP5_58_u rIL_refitP5_58_u 1092 26 313 0 0 = (336931, 1963688) := by decide +kernel
private theorem refitP5_58_u_1 : pluckerChunk 209 65 65 27 274 3 33 cML_refitP5_58_u rIL_refitP5_58_u 1092 26 287 336931 1963688 = (2333367, 18737646) := by decide +kernel
private theorem refitP5_58_u_2 : pluckerChunk 209 65 65 27 274 3 33 cML_refitP5_58_u rIL_refitP5_58_u 1092 26 261 2333367 18737646 = (6636573, 73291382) := by decide +kernel
private theorem refitP5_58_u_3 : pluckerChunk 209 65 65 27 274 3 33 cML_refitP5_58_u rIL_refitP5_58_u 1092 26 235 6636573 73291382 = (10903542, 188789999) := by decide +kernel
private theorem refitP5_58_u_4 : pluckerChunk 209 65 65 27 274 3 33 cML_refitP5_58_u rIL_refitP5_58_u 1092 26 209 10903542 188789999 = (14508439, 368971583) := by decide +kernel
private theorem refitP5_58_u_5 : pluckerChunk 209 65 65 27 274 3 33 cML_refitP5_58_u rIL_refitP5_58_u 1092 26 183 14508439 368971583 = (17377929, 586218899) := by decide +kernel
private theorem refitP5_58_u_6 : pluckerChunk 209 65 65 27 274 3 33 cML_refitP5_58_u rIL_refitP5_58_u 1092 26 157 17377929 586218899 = (19509227, 802457623) := by decide +kernel
private theorem refitP5_58_u_7 : pluckerChunk 209 65 65 27 274 3 33 cML_refitP5_58_u rIL_refitP5_58_u 1092 26 131 19509227 802457623 = (20902334, 979301912) := by decide +kernel
private theorem refitP5_58_u_8 : pluckerChunk 209 65 65 27 274 3 33 cML_refitP5_58_u rIL_refitP5_58_u 1092 26 105 20902334 979301912 = (21580713, 1082230842) := by decide +kernel
private theorem refitP5_58_u_9 : pluckerChunk 209 65 65 27 274 3 33 cML_refitP5_58_u rIL_refitP5_58_u 1092 26 79 21580713 1082230842 = (21734685, 1109261480) := by decide +kernel
private theorem refitP5_58_u_10 : pluckerChunk 209 65 65 27 274 3 33 cML_refitP5_58_u rIL_refitP5_58_u 1092 26 53 21734685 1109261480 = (21735649, 1109454869) := by decide +kernel
private theorem refitP5_58_u_11 : pluckerChunk 209 65 65 27 274 3 33 cML_refitP5_58_u rIL_refitP5_58_u 1092 26 27 21735649 1109454869 = (21735649, 1109454869) := by decide +kernel
private theorem refitP5_58_u_12 : pluckerChunk 209 65 65 27 274 3 33 cML_refitP5_58_u rIL_refitP5_58_u 1092 26 1 21735649 1109454869 = (21735649, 1109454869) := by decide +kernel
private theorem refitP5_58_u_13 : pluckerChunk 209 65 65 27 274 3 33 cML_refitP5_58_u rIL_refitP5_58_u 1092 1 0 21735649 1109454869 = (21735649, 1109454869) := by decide +kernel
private theorem refitP5_58_u : pluckerUGFast 209 65 65 27 274 3 = (21735649, 1109454869) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_58_u root_refitP5_58_u cm_refitP5_58_u rl_refitP5_58_u
  rw [show 65 + 274 = 26 + 313 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_u_0]
  rw [show 313 = 26 + 287 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_u_1]
  rw [show 287 = 26 + 261 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_u_2]
  rw [show 261 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_u_3]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_u_4]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_u_5]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_u_6]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_u_7]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_u_8]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_u_9]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_u_10]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_u_11]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, refitP5_58_u_12]
  exact refitP5_58_u_13
theorem refitP5_58_checked2601_2900 : proved 2601 2900 refitP5_58 := by
  change skewCheck 2601 2900 699 3 ⟨153,209,65,65,27,92,319⟩ = true
  exact skewCheck_of_vals refitP5_58_stats refitP5_58_rank refitP5_58_u refitP5_58_v (by decide +kernel)

def refitP5_59 : Device := ⟨⟨88,120,37,37,16,20,97⟩, 189, 0⟩
private theorem refitP5_59_stats : triStatsFast 120 37 37 16 = (38335, 2642684, 908208) := by decide +kernel
private theorem refitP5_59_rank_0 : triRankChunk 88 37 37 16 70 51 0 = 321976 := by decide +kernel
private theorem refitP5_59_rank_1 : triRankChunk 88 37 37 16 51 0 321976 = 987322 := by decide +kernel
private theorem refitP5_59_rank : triRankFastB 88 120 37 37 16 = 987322 := by
  apply triRankFastB_of_chunk
  rw [show 120 + 1 = 70 + 51 by decide, triRankChunk_add, Nat.zero_add, refitP5_59_rank_0]
  exact refitP5_59_rank_1
private def cML_refitP5_59_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 254, 269, 283, 296, 308, 319, 329, 338, 346, 353, 359, 364, 368, 371, 373]
private def rIL_refitP5_59_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362]
private theorem cMF_refitP5_59_v : cFastB 37 37 16 157 37 37 = 374 := by decide +kernel
private theorem root_refitP5_59_v : Nat.sqrt 374 = 19 := by decide +kernel
private theorem cm_refitP5_59_v : buildCMid 37 37 16 157 (nmin (120 + 1) 37) 0 = cML_refitP5_59_v := by decide +kernel
private theorem rl_refitP5_59_v : buildRInf 20 374 200 1 = rIL_refitP5_59_v := by decide +kernel
private theorem refitP5_59_v_0 : pluckerChunk 120 37 37 16 157 20 19 cML_refitP5_59_v rIL_refitP5_59_v 374 26 168 0 0 = (153657, 3510345) := by decide +kernel
private theorem refitP5_59_v_1 : pluckerChunk 120 37 37 16 157 20 19 cML_refitP5_59_v rIL_refitP5_59_v 374 26 142 153657 3510345 = (792539, 22138113) := by decide +kernel
private theorem refitP5_59_v_2 : pluckerChunk 120 37 37 16 157 20 19 cML_refitP5_59_v rIL_refitP5_59_v 374 26 116 792539 22138113 = (1277621, 47289850) := by decide +kernel
private theorem refitP5_59_v_3 : pluckerChunk 120 37 37 16 157 20 19 cML_refitP5_59_v rIL_refitP5_59_v 374 26 90 1277621 47289850 = (1509895, 65178977) := by decide +kernel
private theorem refitP5_59_v_4 : pluckerChunk 120 37 37 16 157 20 19 cML_refitP5_59_v rIL_refitP5_59_v 374 26 64 1509895 65178977 = (1537210, 67882393) := by decide +kernel
private theorem refitP5_59_v_5 : pluckerChunk 120 37 37 16 157 20 19 cML_refitP5_59_v rIL_refitP5_59_v 374 26 38 1537210 67882393 = (1537210, 67882393) := by decide +kernel
private theorem refitP5_59_v_6 : pluckerChunk 120 37 37 16 157 20 19 cML_refitP5_59_v rIL_refitP5_59_v 374 26 12 1537210 67882393 = (1537210, 67882393) := by decide +kernel
private theorem refitP5_59_v_7 : pluckerChunk 120 37 37 16 157 20 19 cML_refitP5_59_v rIL_refitP5_59_v 374 12 0 1537210 67882393 = (1537210, 67882393) := by decide +kernel
private theorem refitP5_59_v : pluckerUGFast 120 37 37 16 157 20 = (1537210, 67882393) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_59_v root_refitP5_59_v cm_refitP5_59_v rl_refitP5_59_v
  rw [show 37 + 157 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, refitP5_59_v_0]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, refitP5_59_v_1]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, refitP5_59_v_2]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, refitP5_59_v_3]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, refitP5_59_v_4]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, refitP5_59_v_5]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, refitP5_59_v_6]
  exact refitP5_59_v_7
private def cML_refitP5_59_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 254, 269, 283, 296, 308, 319, 329, 338, 346, 353, 359, 364, 368, 371, 373]
private def rIL_refitP5_59_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361]
private theorem cMF_refitP5_59_u : cFastB 37 37 16 157 37 37 = 374 := by decide +kernel
private theorem root_refitP5_59_u : Nat.sqrt 374 = 19 := by decide +kernel
private theorem cm_refitP5_59_u : buildCMid 37 37 16 157 (nmin (120 + 1) 37) 0 = cML_refitP5_59_u := by decide +kernel
private theorem rl_refitP5_59_u : buildRInf 0 374 200 1 = rIL_refitP5_59_u := by decide +kernel
private theorem refitP5_59_u_0 : pluckerChunk 120 37 37 16 157 0 19 cML_refitP5_59_u rIL_refitP5_59_u 374 26 168 0 0 = (188237, 534505) := by decide +kernel
private theorem refitP5_59_u_1 : pluckerChunk 120 37 37 16 157 0 19 cML_refitP5_59_u rIL_refitP5_59_u 374 26 142 188237 534505 = (1021835, 6218925) := by decide +kernel
private theorem refitP5_59_u_2 : pluckerChunk 120 37 37 16 157 0 19 cML_refitP5_59_u rIL_refitP5_59_u 374 26 116 1021835 6218925 = (1792077, 23649078) := by decide +kernel
private theorem refitP5_59_u_3 : pluckerChunk 120 37 37 16 157 0 19 cML_refitP5_59_u rIL_refitP5_59_u 374 26 90 1792077 23649078 = (2315223, 48487385) := by decide +kernel
private theorem refitP5_59_u_4 : pluckerChunk 120 37 37 16 157 0 19 cML_refitP5_59_u rIL_refitP5_59_u 374 26 64 2315223 48487385 = (2585840, 68067329) := by decide +kernel
private theorem refitP5_59_u_5 : pluckerChunk 120 37 37 16 157 0 19 cML_refitP5_59_u rIL_refitP5_59_u 374 26 38 2585840 68067329 = (2641974, 73367246) := by decide +kernel
private theorem refitP5_59_u_6 : pluckerChunk 120 37 37 16 157 0 19 cML_refitP5_59_u rIL_refitP5_59_u 374 26 12 2641974 73367246 = (2641987, 73368782) := by decide +kernel
private theorem refitP5_59_u_7 : pluckerChunk 120 37 37 16 157 0 19 cML_refitP5_59_u rIL_refitP5_59_u 374 12 0 2641987 73368782 = (2641987, 73368782) := by decide +kernel
private theorem refitP5_59_u : pluckerUGFast 120 37 37 16 157 0 = (2641987, 73368782) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_59_u root_refitP5_59_u cm_refitP5_59_u rl_refitP5_59_u
  rw [show 37 + 157 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, refitP5_59_u_0]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, refitP5_59_u_1]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, refitP5_59_u_2]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, refitP5_59_u_3]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, refitP5_59_u_4]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, refitP5_59_u_5]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, refitP5_59_u_6]
  exact refitP5_59_u_7
theorem refitP5_59_checked2601_2900 : proved 2601 2900 refitP5_59 := by
  change skewCheck 2601 2900 189 0 ⟨88,120,37,37,16,20,97⟩ = true
  exact skewCheck_of_vals refitP5_59_stats refitP5_59_rank refitP5_59_u refitP5_59_v (by decide +kernel)

def refitP5_60 : Device := ⟨⟨67,92,28,28,11,13,97⟩, 189, 0⟩
private theorem refitP5_60_stats : triStatsFast 92 28 28 11 = (17064, 900198, 301766) := by decide +kernel
private theorem refitP5_60_rank_0 : triRankChunk 67 28 28 11 70 23 0 = 232539 := by decide +kernel
private theorem refitP5_60_rank_1 : triRankChunk 67 28 28 11 23 0 232539 = 333494 := by decide +kernel
private theorem refitP5_60_rank : triRankFastB 67 92 28 28 11 = 333494 := by
  apply triRankFastB_of_chunk
  rw [show 92 + 1 = 70 + 23 by decide, triRankChunk_add, Nat.zero_add, refitP5_60_rank_0]
  exact refitP5_60_rank_1
private def cML_refitP5_60_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_refitP5_60_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211]
private theorem cMF_refitP5_60_v : cFastB 28 28 11 120 28 28 = 216 := by decide +kernel
private theorem root_refitP5_60_v : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_refitP5_60_v : buildCMid 28 28 11 120 (nmin (92 + 1) 28) 0 = cML_refitP5_60_v := by decide +kernel
private theorem rl_refitP5_60_v : buildRInf 13 216 200 1 = rIL_refitP5_60_v := by decide +kernel
private theorem refitP5_60_v_0 : pluckerChunk 92 28 28 11 120 13 14 cML_refitP5_60_v rIL_refitP5_60_v 216 26 122 0 0 = (117135, 1858435) := by decide +kernel
private theorem refitP5_60_v_1 : pluckerChunk 92 28 28 11 120 13 14 cML_refitP5_60_v rIL_refitP5_60_v 216 26 96 117135 1858435 = (403002, 9569949) := by decide +kernel
private theorem refitP5_60_v_2 : pluckerChunk 92 28 28 11 120 13 14 cML_refitP5_60_v rIL_refitP5_60_v 216 26 70 403002 9569949 = (545300, 16952440) := by decide +kernel
private theorem refitP5_60_v_3 : pluckerChunk 92 28 28 11 120 13 14 cML_refitP5_60_v rIL_refitP5_60_v 216 26 44 545300 16952440 = (563493, 18281454) := by decide +kernel
private theorem refitP5_60_v_4 : pluckerChunk 92 28 28 11 120 13 14 cML_refitP5_60_v rIL_refitP5_60_v 216 26 18 563493 18281454 = (563493, 18281454) := by decide +kernel
private theorem refitP5_60_v_5 : pluckerChunk 92 28 28 11 120 13 14 cML_refitP5_60_v rIL_refitP5_60_v 216 18 0 563493 18281454 = (563493, 18281454) := by decide +kernel
private theorem refitP5_60_v : pluckerUGFast 92 28 28 11 120 13 = (563493, 18281454) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_60_v root_refitP5_60_v cm_refitP5_60_v rl_refitP5_60_v
  rw [show 28 + 120 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, refitP5_60_v_0]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, refitP5_60_v_1]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, refitP5_60_v_2]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, refitP5_60_v_3]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, refitP5_60_v_4]
  exact refitP5_60_v_5
private def cML_refitP5_60_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_refitP5_60_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210]
private theorem cMF_refitP5_60_u : cFastB 28 28 11 120 28 28 = 216 := by decide +kernel
private theorem root_refitP5_60_u : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_refitP5_60_u : buildCMid 28 28 11 120 (nmin (92 + 1) 28) 0 = cML_refitP5_60_u := by decide +kernel
private theorem rl_refitP5_60_u : buildRInf 0 216 200 1 = rIL_refitP5_60_u := by decide +kernel
private theorem refitP5_60_u_0 : pluckerChunk 92 28 28 11 120 0 14 cML_refitP5_60_u rIL_refitP5_60_u 216 26 122 0 0 = (139583, 398267) := by decide +kernel
private theorem refitP5_60_u_1 : pluckerChunk 92 28 28 11 120 0 14 cML_refitP5_60_u rIL_refitP5_60_u 216 26 96 139583 398267 = (523009, 4241072) := by decide +kernel
private theorem refitP5_60_u_2 : pluckerChunk 92 28 28 11 120 0 14 cML_refitP5_60_u rIL_refitP5_60_u 216 26 70 523009 4241072 = (779176, 12452035) := by decide +kernel
private theorem refitP5_60_u_3 : pluckerChunk 92 28 28 11 120 0 14 cML_refitP5_60_u rIL_refitP5_60_u 216 26 44 779176 12452035 = (889919, 18693653) := by decide +kernel
private theorem refitP5_60_u_4 : pluckerChunk 92 28 28 11 120 0 14 cML_refitP5_60_u rIL_refitP5_60_u 216 26 18 889919 18693653 = (899219, 19404780) := by decide +kernel
private theorem refitP5_60_u_5 : pluckerChunk 92 28 28 11 120 0 14 cML_refitP5_60_u rIL_refitP5_60_u 216 18 0 899219 19404780 = (899219, 19404780) := by decide +kernel
private theorem refitP5_60_u : pluckerUGFast 92 28 28 11 120 0 = (899219, 19404780) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_60_u root_refitP5_60_u cm_refitP5_60_u rl_refitP5_60_u
  rw [show 28 + 120 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, refitP5_60_u_0]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, refitP5_60_u_1]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, refitP5_60_u_2]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, refitP5_60_u_3]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, refitP5_60_u_4]
  exact refitP5_60_u_5
theorem refitP5_60_checked2601_2900 : proved 2601 2900 refitP5_60 := by
  change skewCheck 2601 2900 189 0 ⟨67,92,28,28,11,13,97⟩ = true
  exact skewCheck_of_vals refitP5_60_stats refitP5_60_rank refitP5_60_u refitP5_60_v (by decide +kernel)

def refitP5_61 : Device := ⟨⟨52,71,21,21,8,8,119⟩, 189, 0⟩
private theorem refitP5_61_stats : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem refitP5_61_rank_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem refitP5_61_rank_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
private theorem refitP5_61_rank : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, refitP5_61_rank_0]
  exact refitP5_61_rank_1
private def cML_refitP5_61_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_refitP5_61_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117]
private theorem cMF_refitP5_61_v : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_refitP5_61_v : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_refitP5_61_v : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_refitP5_61_v := by decide +kernel
private theorem rl_refitP5_61_v : buildRInf 8 126 200 1 = rIL_refitP5_61_v := by decide +kernel
private theorem refitP5_61_v_0 : pluckerChunk 71 21 21 8 92 8 11 cML_refitP5_61_v rIL_refitP5_61_v 126 26 87 0 0 = (81223, 938147) := by decide +kernel
private theorem refitP5_61_v_1 : pluckerChunk 71 21 21 8 92 8 11 cML_refitP5_61_v rIL_refitP5_61_v 126 26 61 81223 938147 = (188577, 3858298) := by decide +kernel
private theorem refitP5_61_v_2 : pluckerChunk 71 21 21 8 92 8 11 cML_refitP5_61_v rIL_refitP5_61_v 126 26 35 188577 3858298 = (213843, 5102488) := by decide +kernel
private theorem refitP5_61_v_3 : pluckerChunk 71 21 21 8 92 8 11 cML_refitP5_61_v rIL_refitP5_61_v 126 26 9 213843 5102488 = (213843, 5102488) := by decide +kernel
private theorem refitP5_61_v_4 : pluckerChunk 71 21 21 8 92 8 11 cML_refitP5_61_v rIL_refitP5_61_v 126 9 0 213843 5102488 = (213843, 5102488) := by decide +kernel
private theorem refitP5_61_v : pluckerUGFast 71 21 21 8 92 8 = (213843, 5102488) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_61_v root_refitP5_61_v cm_refitP5_61_v rl_refitP5_61_v
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, refitP5_61_v_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, refitP5_61_v_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, refitP5_61_v_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, refitP5_61_v_3]
  exact refitP5_61_v_4
private def cML_refitP5_61_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_refitP5_61_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_refitP5_61_u : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_refitP5_61_u : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_refitP5_61_u : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_refitP5_61_u := by decide +kernel
private theorem rl_refitP5_61_u : buildRInf 0 126 200 1 = rIL_refitP5_61_u := by decide +kernel
private theorem refitP5_61_u_0 : pluckerChunk 71 21 21 8 92 0 11 cML_refitP5_61_u rIL_refitP5_61_u 126 26 87 0 0 = (94516, 294947) := by decide +kernel
private theorem refitP5_61_u_1 : pluckerChunk 71 21 21 8 92 0 11 cML_refitP5_61_u rIL_refitP5_61_u 126 26 61 94516 294947 = (243598, 2520412) := by decide +kernel
private theorem refitP5_61_u_2 : pluckerChunk 71 21 21 8 92 0 11 cML_refitP5_61_u rIL_refitP5_61_u 126 26 35 243598 2520412 = (309172, 5050697) := by decide +kernel
private theorem refitP5_61_u_3 : pluckerChunk 71 21 21 8 92 0 11 cML_refitP5_61_u rIL_refitP5_61_u 126 26 9 309172 5050697 = (313918, 5326452) := by decide +kernel
private theorem refitP5_61_u_4 : pluckerChunk 71 21 21 8 92 0 11 cML_refitP5_61_u rIL_refitP5_61_u 126 9 0 313918 5326452 = (313918, 5326452) := by decide +kernel
private theorem refitP5_61_u : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_61_u root_refitP5_61_u cm_refitP5_61_u rl_refitP5_61_u
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, refitP5_61_u_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, refitP5_61_u_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, refitP5_61_u_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, refitP5_61_u_3]
  exact refitP5_61_u_4
theorem refitP5_61_checked2601_2900 : proved 2601 2900 refitP5_61 := by
  change skewCheck 2601 2900 189 0 ⟨52,71,21,21,8,8,119⟩ = true
  exact skewCheck_of_vals refitP5_61_stats refitP5_61_rank refitP5_61_u refitP5_61_v (by decide +kernel)

def refitP5_62 : Device := ⟨⟨44,60,18,18,7,1,54⟩, 130, 0⟩
private theorem refitP5_62_stats : triStatsFast 60 18 18 7 = (4992, 171400, 56384) := by decide +kernel
private theorem refitP5_62_rank_0 : triRankChunk 44 18 18 7 61 0 0 = 65271 := by decide +kernel
private theorem refitP5_62_rank : triRankFastB 44 60 18 18 7 = 65271 := by
  apply triRankFastB_of_chunk
  exact refitP5_62_rank_0
private def cML_refitP5_62_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_refitP5_62_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_refitP5_62_v : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_refitP5_62_v : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_refitP5_62_v : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_refitP5_62_v := by decide +kernel
private theorem rl_refitP5_62_v : buildRInf 1 96 200 1 = rIL_refitP5_62_v := by decide +kernel
private theorem refitP5_62_v_0 : pluckerChunk 60 18 18 7 78 1 9 cML_refitP5_62_v rIL_refitP5_62_v 96 26 70 0 0 = (66835, 314362) := by decide +kernel
private theorem refitP5_62_v_1 : pluckerChunk 60 18 18 7 78 1 9 cML_refitP5_62_v rIL_refitP5_62_v 96 26 44 66835 314362 = (143176, 1809293) := by decide +kernel
private theorem refitP5_62_v_2 : pluckerChunk 60 18 18 7 78 1 9 cML_refitP5_62_v rIL_refitP5_62_v 96 26 18 143176 1809293 = (158976, 2454306) := by decide +kernel
private theorem refitP5_62_v_3 : pluckerChunk 60 18 18 7 78 1 9 cML_refitP5_62_v rIL_refitP5_62_v 96 18 0 158976 2454306 = (158976, 2454306) := by decide +kernel
private theorem refitP5_62_v : pluckerUGFast 60 18 18 7 78 1 = (158976, 2454306) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_62_v root_refitP5_62_v cm_refitP5_62_v rl_refitP5_62_v
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, refitP5_62_v_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, refitP5_62_v_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, refitP5_62_v_2]
  exact refitP5_62_v_3
private def cML_refitP5_62_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_refitP5_62_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_refitP5_62_u : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_refitP5_62_u : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_refitP5_62_u : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_refitP5_62_u := by decide +kernel
private theorem rl_refitP5_62_u : buildRInf 0 96 200 1 = rIL_refitP5_62_u := by decide +kernel
private theorem refitP5_62_u_0 : pluckerChunk 60 18 18 7 78 0 9 cML_refitP5_62_u rIL_refitP5_62_u 96 26 70 0 0 = (68546, 239389) := by decide +kernel
private theorem refitP5_62_u_1 : pluckerChunk 60 18 18 7 78 0 9 cML_refitP5_62_u rIL_refitP5_62_u 96 26 44 68546 239389 = (150859, 1666510) := by decide +kernel
private theorem refitP5_62_u_2 : pluckerChunk 60 18 18 7 78 0 9 cML_refitP5_62_u rIL_refitP5_62_u 96 26 18 150859 1666510 = (171250, 2463168) := by decide +kernel
private theorem refitP5_62_u_3 : pluckerChunk 60 18 18 7 78 0 9 cML_refitP5_62_u rIL_refitP5_62_u 96 18 0 171250 2463168 = (171250, 2463168) := by decide +kernel
private theorem refitP5_62_u : pluckerUGFast 60 18 18 7 78 0 = (171250, 2463168) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_62_u root_refitP5_62_u cm_refitP5_62_u rl_refitP5_62_u
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, refitP5_62_u_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, refitP5_62_u_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, refitP5_62_u_2]
  exact refitP5_62_u_3
theorem refitP5_62_checked2601_2900 : proved 2601 2900 refitP5_62 := by
  change skewCheck 2601 2900 130 0 ⟨44,60,18,18,7,1,54⟩ = true
  exact skewCheck_of_vals refitP5_62_stats refitP5_62_rank refitP5_62_u refitP5_62_v (by decide +kernel)

def refitP5_63 : Device := ⟨⟨34,47,13,13,5,0,79⟩, 181, 0⟩
private theorem refitP5_63_stats : triStatsFast 47 13 13 5 = (2241, 59688, 18199) := by decide +kernel
private theorem refitP5_63_rank_0 : triRankChunk 34 13 13 5 48 0 0 = 22665 := by decide +kernel
private theorem refitP5_63_rank : triRankFastB 34 47 13 13 5 = 22665 := by
  apply triRankFastB_of_chunk
  exact refitP5_63_rank_0
private def cML_refitP5_63_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_refitP5_63_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_refitP5_63_v : cFastB 13 13 5 60 13 13 = 54 := by decide +kernel
private theorem root_refitP5_63_v : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_refitP5_63_v : buildCMid 13 13 5 60 (nmin (47 + 1) 13) 0 = cML_refitP5_63_v := by decide +kernel
private theorem rl_refitP5_63_v : buildRInf 0 54 200 1 = rIL_refitP5_63_v := by decide +kernel
private theorem refitP5_63_v_0 : pluckerChunk 47 13 13 5 60 0 7 cML_refitP5_63_v rIL_refitP5_63_v 54 26 47 0 0 = (35302, 166186) := by decide +kernel
private theorem refitP5_63_v_1 : pluckerChunk 47 13 13 5 60 0 7 cML_refitP5_63_v rIL_refitP5_63_v 54 26 21 35302 166186 = (58960, 669347) := by decide +kernel
private theorem refitP5_63_v_2 : pluckerChunk 47 13 13 5 60 0 7 cML_refitP5_63_v rIL_refitP5_63_v 54 21 0 58960 669347 = (59648, 696734) := by decide +kernel
private theorem refitP5_63_v : pluckerUGFast 47 13 13 5 60 0 = (59648, 696734) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_63_v root_refitP5_63_v cm_refitP5_63_v rl_refitP5_63_v
  rw [show 13 + 60 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, refitP5_63_v_0]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, refitP5_63_v_1]
  exact refitP5_63_v_2
theorem refitP5_63_checked2601_2900 : proved 2601 2900 refitP5_63 := by
  change skewCheck 2601 2900 181 0 ⟨34,47,13,13,5,0,79⟩ = true
  exact skewCheck_of_vals refitP5_63_stats refitP5_63_rank refitP5_63_v refitP5_63_v (by decide +kernel)


end Koala7039.Projection.Cases
