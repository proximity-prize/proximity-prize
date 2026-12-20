import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows9
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refit40_1 : Device := ⟨⟨87,119,32,32,11,21,393⟩, 25000, 10⟩
private theorem refit40_1_stats : triStatsFast 119 32 32 11 = (27456, 1846394, 546788) := by decide +kernel
private theorem refit40_1_rank_0 : triRankChunk 87 32 32 11 70 50 0 = 217712 := by decide +kernel
private theorem refit40_1_rank_1 : triRankChunk 87 32 32 11 50 0 217712 = 713790 := by decide +kernel
private theorem refit40_1_rank : triRankFastB 87 119 32 32 11 = 713790 := by
  apply triRankFastB_of_chunk
  rw [show 119 + 1 = 70 + 50 by decide, triRankChunk_add, Nat.zero_add, refit40_1_rank_0]
  exact refit40_1_rank_1
private def cML_refit40_1_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_refit40_1_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem cMF_refit40_1_v : cFastB 32 32 11 151 32 32 = 264 := by decide +kernel
private theorem root_refit40_1_v : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_refit40_1_v : buildCMid 32 32 11 151 (nmin (119 + 1) 32) 0 = cML_refit40_1_v := by decide +kernel
private theorem rl_refit40_1_v : buildRInf 21 264 200 1 = rIL_refit40_1_v := by decide +kernel
private theorem refit40_1_v_0 : pluckerChunk 119 32 32 11 151 21 16 cML_refit40_1_v rIL_refit40_1_v 264 26 157 0 0 = (149929, 3576814) := by decide +kernel
private theorem refit40_1_v_1 : pluckerChunk 119 32 32 11 151 21 16 cML_refit40_1_v rIL_refit40_1_v 264 26 131 149929 3576814 = (618705, 19047912) := by decide +kernel
private theorem refit40_1_v_2 : pluckerChunk 119 32 32 11 151 21 16 cML_refit40_1_v rIL_refit40_1_v 264 26 105 618705 19047912 = (931017, 37043474) := by decide +kernel
private theorem refit40_1_v_3 : pluckerChunk 119 32 32 11 151 21 16 cML_refit40_1_v rIL_refit40_1_v 264 26 79 931017 37043474 = (1064946, 48085591) := by decide +kernel
private theorem refit40_1_v_4 : pluckerChunk 119 32 32 11 151 21 16 cML_refit40_1_v rIL_refit40_1_v 264 26 53 1064946 48085591 = (1073010, 48923485) := by decide +kernel
private theorem refit40_1_v_5 : pluckerChunk 119 32 32 11 151 21 16 cML_refit40_1_v rIL_refit40_1_v 264 26 27 1073010 48923485 = (1073010, 48923485) := by decide +kernel
private theorem refit40_1_v_6 : pluckerChunk 119 32 32 11 151 21 16 cML_refit40_1_v rIL_refit40_1_v 264 26 1 1073010 48923485 = (1073010, 48923485) := by decide +kernel
private theorem refit40_1_v_7 : pluckerChunk 119 32 32 11 151 21 16 cML_refit40_1_v rIL_refit40_1_v 264 1 0 1073010 48923485 = (1073010, 48923485) := by decide +kernel
private theorem refit40_1_v : pluckerUGFast 119 32 32 11 151 21 = (1073010, 48923485) := by
  apply pluckerUGFast_of_chunk cMF_refit40_1_v root_refit40_1_v cm_refit40_1_v rl_refit40_1_v
  rw [show 32 + 151 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, refit40_1_v_0]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, refit40_1_v_1]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, refit40_1_v_2]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, refit40_1_v_3]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, refit40_1_v_4]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, refit40_1_v_5]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, refit40_1_v_6]
  exact refit40_1_v_7
private def cML_refit40_1_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_refit40_1_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255]
private theorem cMF_refit40_1_u : cFastB 32 32 11 151 32 32 = 264 := by decide +kernel
private theorem root_refit40_1_u : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_refit40_1_u : buildCMid 32 32 11 151 (nmin (119 + 1) 32) 0 = cML_refit40_1_u := by decide +kernel
private theorem rl_refit40_1_u : buildRInf 10 264 200 1 = rIL_refit40_1_u := by decide +kernel
private theorem refit40_1_u_0 : pluckerChunk 119 32 32 11 151 10 16 cML_refit40_1_u rIL_refit40_1_u 264 26 157 0 0 = (168915, 2171080) := by decide +kernel
private theorem refit40_1_u_1 : pluckerChunk 119 32 32 11 151 10 16 cML_refit40_1_u rIL_refit40_1_u 264 26 131 168915 2171080 = (712487, 13999174) := by decide +kernel
private theorem refit40_1_u_2 : pluckerChunk 119 32 32 11 151 10 16 cML_refit40_1_u rIL_refit40_1_u 264 26 105 712487 13999174 = (1103475, 32100218) := by decide +kernel
private theorem refit40_1_u_3 : pluckerChunk 119 32 32 11 151 10 16 cML_refit40_1_u rIL_refit40_1_u 264 26 79 1103475 32100218 = (1315999, 47332318) := by decide +kernel
private theorem refit40_1_u_4 : pluckerChunk 119 32 32 11 151 10 16 cML_refit40_1_u rIL_refit40_1_u 264 26 53 1315999 47332318 = (1361719, 51639594) := by decide +kernel
private theorem refit40_1_u_5 : pluckerChunk 119 32 32 11 151 10 16 cML_refit40_1_u rIL_refit40_1_u 264 26 27 1361719 51639594 = (1361719, 51639594) := by decide +kernel
private theorem refit40_1_u_6 : pluckerChunk 119 32 32 11 151 10 16 cML_refit40_1_u rIL_refit40_1_u 264 26 1 1361719 51639594 = (1361719, 51639594) := by decide +kernel
private theorem refit40_1_u_7 : pluckerChunk 119 32 32 11 151 10 16 cML_refit40_1_u rIL_refit40_1_u 264 1 0 1361719 51639594 = (1361719, 51639594) := by decide +kernel
private theorem refit40_1_u : pluckerUGFast 119 32 32 11 151 10 = (1361719, 51639594) := by
  apply pluckerUGFast_of_chunk cMF_refit40_1_u root_refit40_1_u cm_refit40_1_u rl_refit40_1_u
  rw [show 32 + 151 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, refit40_1_u_0]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, refit40_1_u_1]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, refit40_1_u_2]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, refit40_1_u_3]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, refit40_1_u_4]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, refit40_1_u_5]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, refit40_1_u_6]
  exact refit40_1_u_7
theorem refit40_1_checked3101_3200 : proved 3101 3200 refit40_1 := by
  change skewCheck 3101 3200 25000 10 ⟨87,119,32,32,11,21,393⟩ = true
  exact skewCheck_of_vals refit40_1_stats refit40_1_rank refit40_1_u refit40_1_v (by decide +kernel)

def refit40_2 : Device := ⟨⟨157,216,60,56,21,56,702⟩, 20000000, 21⟩
private theorem refit40_2_stats : triStatsFast 216 60 56 21 = (162970, 19946715, 6087018) := by decide +kernel
private theorem refit40_2_rank_0 : triRankChunk 157 60 56 21 70 147 0 = 307389 := by decide +kernel
private theorem refit40_2_rank_1 : triRankChunk 157 60 56 21 70 77 307389 = 3165984 := by decide +kernel
private theorem refit40_2_rank_2 : triRankChunk 157 60 56 21 70 7 3165984 = 7513849 := by decide +kernel
private theorem refit40_2_rank_3 : triRankChunk 157 60 56 21 7 0 7513849 = 7526659 := by decide +kernel
private theorem refit40_2_rank : triRankFastB 157 216 60 56 21 = 7526659 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 70 + 147 by decide, triRankChunk_add, Nat.zero_add, refit40_2_rank_0]
  rw [show 147 = 70 + 77 by decide, triRankChunk_add, Nat.zero_add, refit40_2_rank_1]
  rw [show 77 = 70 + 7 by decide, triRankChunk_add, Nat.zero_add, refit40_2_rank_2]
  exact refit40_2_rank_3
private def cML_refit40_2_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 539, 561, 583, 605, 627, 649, 670, 690, 709, 727, 744, 760, 775, 789, 802, 814, 825, 835, 844, 852, 859, 865]
private def rIL_refit40_2_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_refit40_2_v : cFastB 60 56 21 276 56 60 = 870 := by decide +kernel
private theorem root_refit40_2_v : Nat.sqrt 870 = 29 := by decide +kernel
private theorem cm_refit40_2_v : buildCMid 60 56 21 276 (nmin (216 + 1) 56) 0 = cML_refit40_2_v := by decide +kernel
private theorem rl_refit40_2_v : buildRInf 56 870 200 1 = rIL_refit40_2_v := by decide +kernel
private theorem refit40_2_v_0 : pluckerChunk 216 60 56 21 276 56 29 cML_refit40_2_v rIL_refit40_2_v 870 26 310 0 0 = (257397, 15143337) := by decide +kernel
private theorem refit40_2_v_1 : pluckerChunk 216 60 56 21 276 56 29 cML_refit40_2_v rIL_refit40_2_v 870 26 284 257397 15143337 = (1736729, 106137487) := by decide +kernel
private theorem refit40_2_v_2 : pluckerChunk 216 60 56 21 276 56 29 cML_refit40_2_v rIL_refit40_2_v 870 26 258 1736729 106137487 = (4300004, 287754426) := by decide +kernel
private theorem refit40_2_v_3 : pluckerChunk 216 60 56 21 276 56 29 cML_refit40_2_v rIL_refit40_2_v 870 26 232 4300004 287754426 = (6374206, 485976606) := by decide +kernel
private theorem refit40_2_v_4 : pluckerChunk 216 60 56 21 276 56 29 cML_refit40_2_v rIL_refit40_2_v 870 26 206 6374206 485976606 = (7860288, 666598450) := by decide +kernel
private theorem refit40_2_v_5 : pluckerChunk 216 60 56 21 276 56 29 cML_refit40_2_v rIL_refit40_2_v 870 26 180 7860288 666598450 = (8758250, 799037718) := by decide +kernel
private theorem refit40_2_v_6 : pluckerChunk 216 60 56 21 276 56 29 cML_refit40_2_v rIL_refit40_2_v 870 26 154 8758250 799037718 = (9082733, 855236312) := by decide +kernel
private theorem refit40_2_v_7 : pluckerChunk 216 60 56 21 276 56 29 cML_refit40_2_v rIL_refit40_2_v 870 26 128 9082733 855236312 = (9096257, 857917768) := by decide +kernel
private theorem refit40_2_v_8 : pluckerChunk 216 60 56 21 276 56 29 cML_refit40_2_v rIL_refit40_2_v 870 26 102 9096257 857917768 = (9096257, 857917768) := by decide +kernel
private theorem refit40_2_v_9 : pluckerChunk 216 60 56 21 276 56 29 cML_refit40_2_v rIL_refit40_2_v 870 26 76 9096257 857917768 = (9096257, 857917768) := by decide +kernel
private theorem refit40_2_v_10 : pluckerChunk 216 60 56 21 276 56 29 cML_refit40_2_v rIL_refit40_2_v 870 26 50 9096257 857917768 = (9096257, 857917768) := by decide +kernel
private theorem refit40_2_v_11 : pluckerChunk 216 60 56 21 276 56 29 cML_refit40_2_v rIL_refit40_2_v 870 26 24 9096257 857917768 = (9096257, 857917768) := by decide +kernel
private theorem refit40_2_v_12 : pluckerChunk 216 60 56 21 276 56 29 cML_refit40_2_v rIL_refit40_2_v 870 24 0 9096257 857917768 = (9096257, 857917768) := by decide +kernel
private theorem refit40_2_v : pluckerUGFast 216 60 56 21 276 56 = (9096257, 857917768) := by
  apply pluckerUGFast_of_chunk cMF_refit40_2_v root_refit40_2_v cm_refit40_2_v rl_refit40_2_v
  rw [show 60 + 276 = 26 + 310 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_v_0]
  rw [show 310 = 26 + 284 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_v_1]
  rw [show 284 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_v_2]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_v_3]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_v_4]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_v_5]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_v_6]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_v_7]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_v_8]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_v_9]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_v_10]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_v_11]
  exact refit40_2_v_12
private def cML_refit40_2_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 539, 561, 583, 605, 627, 649, 670, 690, 709, 727, 744, 760, 775, 789, 802, 814, 825, 835, 844, 852, 859, 865]
private def rIL_refit40_2_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828, 867]
private theorem cMF_refit40_2_u : cFastB 60 56 21 276 56 60 = 870 := by decide +kernel
private theorem root_refit40_2_u : Nat.sqrt 870 = 29 := by decide +kernel
private theorem cm_refit40_2_u : buildCMid 60 56 21 276 (nmin (216 + 1) 56) 0 = cML_refit40_2_u := by decide +kernel
private theorem rl_refit40_2_u : buildRInf 21 870 200 1 = rIL_refit40_2_u := by decide +kernel
private theorem refit40_2_u_0 : pluckerChunk 216 60 56 21 276 21 29 cML_refit40_2_u rIL_refit40_2_u 870 26 310 0 0 = (317912, 7575532) := by decide +kernel
private theorem refit40_2_u_1 : pluckerChunk 216 60 56 21 276 21 29 cML_refit40_2_u rIL_refit40_2_u 870 26 284 317912 7575532 = (2180634, 56907957) := by decide +kernel
private theorem refit40_2_u_2 : pluckerChunk 216 60 56 21 276 21 29 cML_refit40_2_u rIL_refit40_2_u 870 26 258 2180634 56907957 = (5516780, 175499097) := by decide +kernel
private theorem refit40_2_u_3 : pluckerChunk 216 60 56 21 276 21 29 cML_refit40_2_u rIL_refit40_2_u 870 26 232 5516780 175499097 = (8393316, 348318471) := by decide +kernel
private theorem refit40_2_u_4 : pluckerChunk 216 60 56 21 276 21 29 cML_refit40_2_u rIL_refit40_2_u 870 26 206 8393316 348318471 = (10681732, 545258877) := by decide +kernel
private theorem refit40_2_u_5 : pluckerChunk 216 60 56 21 276 21 29 cML_refit40_2_u rIL_refit40_2_u 870 26 180 10681732 545258877 = (12382028, 735738075) := by decide +kernel
private theorem refit40_2_u_6 : pluckerChunk 216 60 56 21 276 21 29 cML_refit40_2_u rIL_refit40_2_u 870 26 154 12382028 735738075 = (13494204, 889173825) := by decide +kernel
private theorem refit40_2_u_7 : pluckerChunk 216 60 56 21 276 21 29 cML_refit40_2_u rIL_refit40_2_u 870 26 128 13494204 889173825 = (14020045, 975273788) := by decide +kernel
private theorem refit40_2_u_8 : pluckerChunk 216 60 56 21 276 21 29 cML_refit40_2_u rIL_refit40_2_u 870 26 102 14020045 975273788 = (14094759, 989343293) := by decide +kernel
private theorem refit40_2_u_9 : pluckerChunk 216 60 56 21 276 21 29 cML_refit40_2_u rIL_refit40_2_u 870 26 76 14094759 989343293 = (14094759, 989343293) := by decide +kernel
private theorem refit40_2_u_10 : pluckerChunk 216 60 56 21 276 21 29 cML_refit40_2_u rIL_refit40_2_u 870 26 50 14094759 989343293 = (14094759, 989343293) := by decide +kernel
private theorem refit40_2_u_11 : pluckerChunk 216 60 56 21 276 21 29 cML_refit40_2_u rIL_refit40_2_u 870 26 24 14094759 989343293 = (14094759, 989343293) := by decide +kernel
private theorem refit40_2_u_12 : pluckerChunk 216 60 56 21 276 21 29 cML_refit40_2_u rIL_refit40_2_u 870 24 0 14094759 989343293 = (14094759, 989343293) := by decide +kernel
private theorem refit40_2_u : pluckerUGFast 216 60 56 21 276 21 = (14094759, 989343293) := by
  apply pluckerUGFast_of_chunk cMF_refit40_2_u root_refit40_2_u cm_refit40_2_u rl_refit40_2_u
  rw [show 60 + 276 = 26 + 310 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_u_0]
  rw [show 310 = 26 + 284 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_u_1]
  rw [show 284 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_u_2]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_u_3]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_u_4]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_u_5]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_u_6]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_u_7]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_u_8]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_u_9]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_u_10]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, refit40_2_u_11]
  exact refit40_2_u_12
theorem refit40_2_checked3101_3200 : proved 3101 3200 refit40_2 := by
  change skewCheck 3101 3200 20000000 21 ⟨157,216,60,56,21,56,702⟩ = true
  exact skewCheck_of_vals refit40_2_stats refit40_2_rank refit40_2_u refit40_2_v (by decide +kernel)

def refit40_3 : Device := ⟨⟨150,205,61,61,26,37,186⟩, 8500000, 20⟩
private theorem refit40_3_stats : triStatsFast 205 61 61 26 = (170586, 20004570, 6681690) := by decide +kernel
private theorem refit40_3_rank_0 : triRankChunk 150 61 61 26 70 136 0 = 429021 := by decide +kernel
private theorem refit40_3_rank_1 : triRankChunk 150 61 61 26 70 66 429021 = 3871437 := by decide +kernel
private theorem refit40_3_rank_2 : triRankChunk 150 61 61 26 66 0 3871437 = 7481607 := by decide +kernel
private theorem refit40_3_rank : triRankFastB 150 205 61 61 26 = 7481607 := by
  apply triRankFastB_of_chunk
  rw [show 205 + 1 = 70 + 136 by decide, triRankChunk_add, Nat.zero_add, refit40_3_rank_0]
  rw [show 136 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, refit40_3_rank_1]
  exact refit40_3_rank_2
private def cML_refit40_3_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 647, 672, 696, 719, 741, 762, 782, 801, 819, 836, 852, 867, 881, 894, 906, 917, 927, 936, 944, 951, 957, 962, 966, 969, 971]
private def rIL_refit40_3_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_refit40_3_v : cFastB 61 61 26 266 61 61 = 972 := by decide +kernel
private theorem root_refit40_3_v : Nat.sqrt 972 = 31 := by decide +kernel
private theorem cm_refit40_3_v : buildCMid 61 61 26 266 (nmin (205 + 1) 61) 0 = cML_refit40_3_v := by decide +kernel
private theorem rl_refit40_3_v : buildRInf 37 972 200 1 = rIL_refit40_3_v := by decide +kernel
private theorem refit40_3_v_0 : pluckerChunk 205 61 61 26 266 37 31 cML_refit40_3_v rIL_refit40_3_v 972 26 301 0 0 = (271229, 10803498) := by decide +kernel
private theorem refit40_3_v_1 : pluckerChunk 205 61 61 26 266 37 31 cML_refit40_3_v rIL_refit40_3_v 972 26 275 271229 10803498 = (1848753, 77733042) := by decide +kernel
private theorem refit40_3_v_2 : pluckerChunk 205 61 61 26 266 37 31 cML_refit40_3_v rIL_refit40_3_v 972 26 249 1848753 77733042 = (4881277, 230092586) := by decide +kernel
private theorem refit40_3_v_3 : pluckerChunk 205 61 61 26 266 37 31 cML_refit40_3_v rIL_refit40_3_v 972 26 223 4881277 230092586 = (7433515, 420056360) := by decide +kernel
private theorem refit40_3_v_4 : pluckerChunk 205 61 61 26 266 37 31 cML_refit40_3_v rIL_refit40_3_v 972 26 197 7433515 420056360 = (9328681, 610336502) := by decide +kernel
private theorem refit40_3_v_5 : pluckerChunk 205 61 61 26 266 37 31 cML_refit40_3_v rIL_refit40_3_v 972 26 171 9328681 610336502 = (10566775, 766765268) := by decide +kernel
private theorem refit40_3_v_6 : pluckerChunk 205 61 61 26 266 37 31 cML_refit40_3_v rIL_refit40_3_v 972 26 145 10566775 766765268 = (11150198, 855530696) := by decide +kernel
private theorem refit40_3_v_7 : pluckerChunk 205 61 61 26 266 37 31 cML_refit40_3_v rIL_refit40_3_v 972 26 119 11150198 855530696 = (11231191, 869841012) := by decide +kernel
private theorem refit40_3_v_8 : pluckerChunk 205 61 61 26 266 37 31 cML_refit40_3_v rIL_refit40_3_v 972 26 93 11231191 869841012 = (11231191, 869841012) := by decide +kernel
private theorem refit40_3_v_9 : pluckerChunk 205 61 61 26 266 37 31 cML_refit40_3_v rIL_refit40_3_v 972 26 67 11231191 869841012 = (11231191, 869841012) := by decide +kernel
private theorem refit40_3_v_10 : pluckerChunk 205 61 61 26 266 37 31 cML_refit40_3_v rIL_refit40_3_v 972 26 41 11231191 869841012 = (11231191, 869841012) := by decide +kernel
private theorem refit40_3_v_11 : pluckerChunk 205 61 61 26 266 37 31 cML_refit40_3_v rIL_refit40_3_v 972 26 15 11231191 869841012 = (11231191, 869841012) := by decide +kernel
private theorem refit40_3_v_12 : pluckerChunk 205 61 61 26 266 37 31 cML_refit40_3_v rIL_refit40_3_v 972 15 0 11231191 869841012 = (11231191, 869841012) := by decide +kernel
private theorem refit40_3_v : pluckerUGFast 205 61 61 26 266 37 = (11231191, 869841012) := by
  apply pluckerUGFast_of_chunk cMF_refit40_3_v root_refit40_3_v cm_refit40_3_v rl_refit40_3_v
  rw [show 61 + 266 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_v_0]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_v_1]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_v_2]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_v_3]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_v_4]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_v_5]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_v_6]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_v_7]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_v_8]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_v_9]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_v_10]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_v_11]
  exact refit40_3_v_12
private def cML_refit40_3_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 647, 672, 696, 719, 741, 762, 782, 801, 819, 836, 852, 867, 881, 894, 906, 917, 927, 936, 944, 951, 957, 962, 966, 969, 971]
private def rIL_refit40_3_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852, 891, 930, 970]
private theorem cMF_refit40_3_u : cFastB 61 61 26 266 61 61 = 972 := by decide +kernel
private theorem root_refit40_3_u : Nat.sqrt 972 = 31 := by decide +kernel
private theorem cm_refit40_3_u : buildCMid 61 61 26 266 (nmin (205 + 1) 61) 0 = cML_refit40_3_u := by decide +kernel
private theorem rl_refit40_3_u : buildRInf 20 972 200 1 = rIL_refit40_3_u := by decide +kernel
private theorem refit40_3_u_0 : pluckerChunk 205 61 61 26 266 20 31 cML_refit40_3_u rIL_refit40_3_u 972 26 301 0 0 = (300622, 6863170) := by decide +kernel
private theorem refit40_3_u_1 : pluckerChunk 205 61 61 26 266 20 31 cML_refit40_3_u rIL_refit40_3_u 972 26 275 300622 6863170 = (2065554, 51717687) := by decide +kernel
private theorem refit40_3_u_2 : pluckerChunk 205 61 61 26 266 20 31 cML_refit40_3_u rIL_refit40_3_u 972 26 249 2065554 51717687 = (5516772, 165038837) := by decide +kernel
private theorem refit40_3_u_3 : pluckerChunk 205 61 61 26 266 20 31 cML_refit40_3_u rIL_refit40_3_u 972 26 223 5516772 165038837 = (8519563, 334851802) := by decide +kernel
private theorem refit40_3_u_4 : pluckerChunk 205 61 61 26 266 20 31 cML_refit40_3_u rIL_refit40_3_u 972 26 197 8519563 334851802 = (10865283, 528409842) := by decide +kernel
private theorem refit40_3_u_5 : pluckerChunk 205 61 61 26 266 20 31 cML_refit40_3_u rIL_refit40_3_u 972 26 171 10865283 528409842 = (12553931, 711545314) := by decide +kernel
private theorem refit40_3_u_6 : pluckerChunk 205 61 61 26 266 20 31 cML_refit40_3_u rIL_refit40_3_u 972 26 145 12553931 711545314 = (13585507, 850090468) := by decide +kernel
private theorem refit40_3_u_7 : pluckerChunk 205 61 61 26 266 20 31 cML_refit40_3_u rIL_refit40_3_u 972 26 119 13585507 850090468 = (13977500, 912713530) := by decide +kernel
private theorem refit40_3_u_8 : pluckerChunk 205 61 61 26 266 20 31 cML_refit40_3_u rIL_refit40_3_u 972 26 93 13977500 912713530 = (14003628, 917522560) := by decide +kernel
private theorem refit40_3_u_9 : pluckerChunk 205 61 61 26 266 20 31 cML_refit40_3_u rIL_refit40_3_u 972 26 67 14003628 917522560 = (14003628, 917522560) := by decide +kernel
private theorem refit40_3_u_10 : pluckerChunk 205 61 61 26 266 20 31 cML_refit40_3_u rIL_refit40_3_u 972 26 41 14003628 917522560 = (14003628, 917522560) := by decide +kernel
private theorem refit40_3_u_11 : pluckerChunk 205 61 61 26 266 20 31 cML_refit40_3_u rIL_refit40_3_u 972 26 15 14003628 917522560 = (14003628, 917522560) := by decide +kernel
private theorem refit40_3_u_12 : pluckerChunk 205 61 61 26 266 20 31 cML_refit40_3_u rIL_refit40_3_u 972 15 0 14003628 917522560 = (14003628, 917522560) := by decide +kernel
private theorem refit40_3_u : pluckerUGFast 205 61 61 26 266 20 = (14003628, 917522560) := by
  apply pluckerUGFast_of_chunk cMF_refit40_3_u root_refit40_3_u cm_refit40_3_u rl_refit40_3_u
  rw [show 61 + 266 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_u_0]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_u_1]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_u_2]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_u_3]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_u_4]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_u_5]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_u_6]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_u_7]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_u_8]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_u_9]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_u_10]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refit40_3_u_11]
  exact refit40_3_u_12
theorem refit40_3_checked3101_3200 : proved 3101 3200 refit40_3 := by
  change skewCheck 3101 3200 8500000 20 ⟨150,205,61,61,26,37,186⟩ = true
  exact skewCheck_of_vals refit40_3_stats refit40_3_rank refit40_3_u refit40_3_v (by decide +kernel)

def refit40_4 : Device := ⟨⟨101,138,41,41,17,17,125⟩, 25000, 13⟩
private theorem refit40_4_stats : triStatsFast 138 41 41 17 = (53325, 4208250, 1396086) := by decide +kernel
private theorem refit40_4_rank_0 : triRankChunk 101 41 41 17 70 69 0 = 323960 := by decide +kernel
private theorem refit40_4_rank_1 : triRankChunk 101 41 41 17 69 0 323960 = 1580444 := by decide +kernel
private theorem refit40_4_rank : triRankFastB 101 138 41 41 17 = 1580444 := by
  apply triRankFastB_of_chunk
  rw [show 138 + 1 = 70 + 69 by decide, triRankChunk_add, Nat.zero_add, refit40_4_rank_0]
  exact refit40_4_rank_1
private def cML_refit40_4_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_refit40_4_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441]
private theorem cMF_refit40_4_v : cFastB 41 41 17 179 41 41 = 450 := by decide +kernel
private theorem root_refit40_4_v : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_refit40_4_v : buildCMid 41 41 17 179 (nmin (138 + 1) 41) 0 = cML_refit40_4_v := by decide +kernel
private theorem rl_refit40_4_v : buildRInf 17 450 200 1 = rIL_refit40_4_v := by decide +kernel
private theorem refit40_4_v_0 : pluckerChunk 138 41 41 17 179 17 21 cML_refit40_4_v rIL_refit40_4_v 450 26 194 0 0 = (189966, 3768792) := by decide +kernel
private theorem refit40_4_v_1 : pluckerChunk 138 41 41 17 179 17 21 cML_refit40_4_v rIL_refit40_4_v 450 26 168 189966 3768792 = (1106191, 26333720) := by decide +kernel
private theorem refit40_4_v_2 : pluckerChunk 138 41 41 17 179 17 21 cML_refit40_4_v rIL_refit40_4_v 450 26 142 1106191 26333720 = (1954103, 64956837) := by decide +kernel
private theorem refit40_4_v_3 : pluckerChunk 138 41 41 17 179 17 21 cML_refit40_4_v rIL_refit40_4_v 450 26 116 1954103 64956837 = (2497815, 103714478) := by decide +kernel
private theorem refit40_4_v_4 : pluckerChunk 138 41 41 17 179 17 21 cML_refit40_4_v rIL_refit40_4_v 450 26 90 2497815 103714478 = (2737737, 126829245) := by decide +kernel
private theorem refit40_4_v_5 : pluckerChunk 138 41 41 17 179 17 21 cML_refit40_4_v rIL_refit40_4_v 450 26 64 2737737 126829245 = (2757807, 129210517) := by decide +kernel
private theorem refit40_4_v_6 : pluckerChunk 138 41 41 17 179 17 21 cML_refit40_4_v rIL_refit40_4_v 450 26 38 2757807 129210517 = (2757807, 129210517) := by decide +kernel
private theorem refit40_4_v_7 : pluckerChunk 138 41 41 17 179 17 21 cML_refit40_4_v rIL_refit40_4_v 450 26 12 2757807 129210517 = (2757807, 129210517) := by decide +kernel
private theorem refit40_4_v_8 : pluckerChunk 138 41 41 17 179 17 21 cML_refit40_4_v rIL_refit40_4_v 450 12 0 2757807 129210517 = (2757807, 129210517) := by decide +kernel
private theorem refit40_4_v : pluckerUGFast 138 41 41 17 179 17 = (2757807, 129210517) := by
  apply pluckerUGFast_of_chunk cMF_refit40_4_v root_refit40_4_v cm_refit40_4_v rl_refit40_4_v
  rw [show 41 + 179 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, refit40_4_v_0]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, refit40_4_v_1]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, refit40_4_v_2]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, refit40_4_v_3]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, refit40_4_v_4]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, refit40_4_v_5]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, refit40_4_v_6]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, refit40_4_v_7]
  exact refit40_4_v_8
private def cML_refit40_4_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_refit40_4_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429]
private theorem cMF_refit40_4_u : cFastB 41 41 17 179 41 41 = 450 := by decide +kernel
private theorem root_refit40_4_u : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_refit40_4_u : buildCMid 41 41 17 179 (nmin (138 + 1) 41) 0 = cML_refit40_4_u := by decide +kernel
private theorem rl_refit40_4_u : buildRInf 13 450 200 1 = rIL_refit40_4_u := by decide +kernel
private theorem refit40_4_u_0 : pluckerChunk 138 41 41 17 179 13 21 cML_refit40_4_u rIL_refit40_4_u 450 26 194 0 0 = (196882, 3118296) := by decide +kernel
private theorem refit40_4_u_1 : pluckerChunk 138 41 41 17 179 13 21 cML_refit40_4_u rIL_refit40_4_u 450 26 168 196882 3118296 = (1152977, 22698964) := by decide +kernel
private theorem refit40_4_u_2 : pluckerChunk 138 41 41 17 179 13 21 cML_refit40_4_u rIL_refit40_4_u 450 26 142 1152977 22698964 = (2053486, 59662908) := by decide +kernel
private theorem refit40_4_u_3 : pluckerChunk 138 41 41 17 179 13 21 cML_refit40_4_u rIL_refit40_4_u 450 26 116 2053486 59662908 = (2649796, 99496403) := by decide +kernel
private theorem refit40_4_u_4 : pluckerChunk 138 41 41 17 179 13 21 cML_refit40_4_u rIL_refit40_4_u 450 26 90 2649796 99496403 = (2941945, 126384499) := by decide +kernel
private theorem refit40_4_u_5 : pluckerChunk 138 41 41 17 179 13 21 cML_refit40_4_u rIL_refit40_4_u 450 26 64 2941945 126384499 = (2983326, 131122458) := by decide +kernel
private theorem refit40_4_u_6 : pluckerChunk 138 41 41 17 179 13 21 cML_refit40_4_u rIL_refit40_4_u 450 26 38 2983326 131122458 = (2983326, 131122458) := by decide +kernel
private theorem refit40_4_u_7 : pluckerChunk 138 41 41 17 179 13 21 cML_refit40_4_u rIL_refit40_4_u 450 26 12 2983326 131122458 = (2983326, 131122458) := by decide +kernel
private theorem refit40_4_u_8 : pluckerChunk 138 41 41 17 179 13 21 cML_refit40_4_u rIL_refit40_4_u 450 12 0 2983326 131122458 = (2983326, 131122458) := by decide +kernel
private theorem refit40_4_u : pluckerUGFast 138 41 41 17 179 13 = (2983326, 131122458) := by
  apply pluckerUGFast_of_chunk cMF_refit40_4_u root_refit40_4_u cm_refit40_4_u rl_refit40_4_u
  rw [show 41 + 179 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, refit40_4_u_0]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, refit40_4_u_1]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, refit40_4_u_2]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, refit40_4_u_3]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, refit40_4_u_4]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, refit40_4_u_5]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, refit40_4_u_6]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, refit40_4_u_7]
  exact refit40_4_u_8
theorem refit40_4_checked3101_3200 : proved 3101 3200 refit40_4 := by
  change skewCheck 3101 3200 25000 13 ⟨101,138,41,41,17,17,125⟩ = true
  exact skewCheck_of_vals refit40_4_stats refit40_4_rank refit40_4_u refit40_4_v (by decide +kernel)

def refit40_5 : Device := ⟨⟨79,108,32,32,13,9,98⟩, 25000, 10⟩
private theorem refit40_5_stats : triStatsFast 108 32 32 13 = (26040, 1607550, 529725) := by decide +kernel
private theorem refit40_5_rank_0 : triRankChunk 79 32 32 13 70 39 0 = 263231 := by decide +kernel
private theorem refit40_5_rank_1 : triRankChunk 79 32 32 13 39 0 263231 = 605041 := by decide +kernel
private theorem refit40_5_rank : triRankFastB 79 108 32 32 13 = 605041 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, refit40_5_rank_0]
  exact refit40_5_rank_1
private def cML_refit40_5_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_refit40_5_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265]
private theorem cMF_refit40_5_v : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_refit40_5_v : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_refit40_5_v : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_refit40_5_v := by decide +kernel
private theorem rl_refit40_5_v : buildRInf 9 280 200 1 = rIL_refit40_5_v := by decide +kernel
private theorem refit40_5_v_0 : pluckerChunk 108 32 32 13 140 9 16 cML_refit40_5_v rIL_refit40_5_v 280 26 146 0 0 = (151928, 1799692) := by decide +kernel
private theorem refit40_5_v_1 : pluckerChunk 108 32 32 13 140 9 16 cML_refit40_5_v rIL_refit40_5_v 280 26 120 151928 1799692 = (659977, 12053200) := by decide +kernel
private theorem refit40_5_v_2 : pluckerChunk 108 32 32 13 140 9 16 cML_refit40_5_v rIL_refit40_5_v 280 26 94 659977 12053200 = (1006817, 27453780) := by decide +kernel
private theorem refit40_5_v_3 : pluckerChunk 108 32 32 13 140 9 16 cML_refit40_5_v rIL_refit40_5_v 280 26 68 1006817 27453780 = (1164416, 38368718) := by decide +kernel
private theorem refit40_5_v_4 : pluckerChunk 108 32 32 13 140 9 16 cML_refit40_5_v rIL_refit40_5_v 280 26 42 1164416 38368718 = (1178697, 39660464) := by decide +kernel
private theorem refit40_5_v_5 : pluckerChunk 108 32 32 13 140 9 16 cML_refit40_5_v rIL_refit40_5_v 280 26 16 1178697 39660464 = (1178697, 39660464) := by decide +kernel
private theorem refit40_5_v_6 : pluckerChunk 108 32 32 13 140 9 16 cML_refit40_5_v rIL_refit40_5_v 280 16 0 1178697 39660464 = (1178697, 39660464) := by decide +kernel
private theorem refit40_5_v : pluckerUGFast 108 32 32 13 140 9 = (1178697, 39660464) := by
  apply pluckerUGFast_of_chunk cMF_refit40_5_v root_refit40_5_v cm_refit40_5_v rl_refit40_5_v
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, refit40_5_v_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, refit40_5_v_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, refit40_5_v_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, refit40_5_v_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, refit40_5_v_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, refit40_5_v_5]
  exact refit40_5_v_6
private def cML_refit40_5_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_refit40_5_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276]
private theorem cMF_refit40_5_u : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_refit40_5_u : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_refit40_5_u : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_refit40_5_u := by decide +kernel
private theorem rl_refit40_5_u : buildRInf 10 280 200 1 = rIL_refit40_5_u := by decide +kernel
private theorem refit40_5_u_0 : pluckerChunk 108 32 32 13 140 10 16 cML_refit40_5_u rIL_refit40_5_u 280 26 146 0 0 = (150199, 1929465) := by decide +kernel
private theorem refit40_5_u_1 : pluckerChunk 108 32 32 13 140 10 16 cML_refit40_5_u rIL_refit40_5_u 280 26 120 150199 1929465 = (650246, 12586545) := by decide +kernel
private theorem refit40_5_u_2 : pluckerChunk 108 32 32 13 140 10 16 cML_refit40_5_u rIL_refit40_5_u 280 26 94 650246 12586545 = (988090, 28003817) := by decide +kernel
private theorem refit40_5_u_3 : pluckerChunk 108 32 32 13 140 10 16 cML_refit40_5_u rIL_refit40_5_u 280 26 68 988090 28003817 = (1136735, 38470831) := by decide +kernel
private theorem refit40_5_u_4 : pluckerChunk 108 32 32 13 140 10 16 cML_refit40_5_u rIL_refit40_5_u 280 26 42 1136735 38470831 = (1147924, 39495727) := by decide +kernel
private theorem refit40_5_u_5 : pluckerChunk 108 32 32 13 140 10 16 cML_refit40_5_u rIL_refit40_5_u 280 26 16 1147924 39495727 = (1147924, 39495727) := by decide +kernel
private theorem refit40_5_u_6 : pluckerChunk 108 32 32 13 140 10 16 cML_refit40_5_u rIL_refit40_5_u 280 16 0 1147924 39495727 = (1147924, 39495727) := by decide +kernel
private theorem refit40_5_u : pluckerUGFast 108 32 32 13 140 10 = (1147924, 39495727) := by
  apply pluckerUGFast_of_chunk cMF_refit40_5_u root_refit40_5_u cm_refit40_5_u rl_refit40_5_u
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, refit40_5_u_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, refit40_5_u_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, refit40_5_u_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, refit40_5_u_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, refit40_5_u_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, refit40_5_u_5]
  exact refit40_5_u_6
theorem refit40_5_checked3101_3200 : proved 3101 3200 refit40_5 := by
  change skewCheck 3101 3200 25000 10 ⟨79,108,32,32,13,9,98⟩ = true
  exact skewCheck_of_vals refit40_5_stats refit40_5_rank refit40_5_u refit40_5_v (by decide +kernel)

def refit40_6 : Device := ⟨⟨73,100,29,29,10,8,114⟩, 8500000, 9⟩
private theorem refit40_6_stats : triStatsFast 100 29 29 10 = (19030, 1084710, 342540) := by decide +kernel
private theorem refit40_6_rank_0 : triRankChunk 73 29 29 10 70 31 0 = 220879 := by decide +kernel
private theorem refit40_6_rank_1 : triRankChunk 73 29 29 10 31 0 220879 = 409859 := by decide +kernel
private theorem refit40_6_rank : triRankFastB 73 100 29 29 10 = 409859 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, refit40_6_rank_0]
  exact refit40_6_rank_1
private def cML_refit40_6_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_refit40_6_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216]
private theorem cMF_refit40_6_v : cFastB 29 29 10 129 29 29 = 220 := by decide +kernel
private theorem root_refit40_6_v : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_refit40_6_v : buildCMid 29 29 10 129 (nmin (100 + 1) 29) 0 = cML_refit40_6_v := by decide +kernel
private theorem rl_refit40_6_v : buildRInf 8 220 200 1 = rIL_refit40_6_v := by decide +kernel
private theorem refit40_6_v_0 : pluckerChunk 100 29 29 10 129 8 14 cML_refit40_6_v rIL_refit40_6_v 220 26 132 0 0 = (138735, 1511082) := by decide +kernel
private theorem refit40_6_v_1 : pluckerChunk 100 29 29 10 129 8 14 cML_refit40_6_v rIL_refit40_6_v 220 26 106 138735 1511082 = (504669, 9298295) := by decide +kernel
private theorem refit40_6_v_2 : pluckerChunk 100 29 29 10 129 8 14 cML_refit40_6_v rIL_refit40_6_v 220 26 80 504669 9298295 = (728139, 19637455) := by decide +kernel
private theorem refit40_6_v_3 : pluckerChunk 100 29 29 10 129 8 14 cML_refit40_6_v rIL_refit40_6_v 220 26 54 728139 19637455 = (804180, 24969930) := by decide +kernel
private theorem refit40_6_v_4 : pluckerChunk 100 29 29 10 129 8 14 cML_refit40_6_v rIL_refit40_6_v 220 26 28 804180 24969930 = (805254, 25068331) := by decide +kernel
private theorem refit40_6_v_5 : pluckerChunk 100 29 29 10 129 8 14 cML_refit40_6_v rIL_refit40_6_v 220 26 2 805254 25068331 = (805254, 25068331) := by decide +kernel
private theorem refit40_6_v_6 : pluckerChunk 100 29 29 10 129 8 14 cML_refit40_6_v rIL_refit40_6_v 220 2 0 805254 25068331 = (805254, 25068331) := by decide +kernel
private theorem refit40_6_v : pluckerUGFast 100 29 29 10 129 8 = (805254, 25068331) := by
  apply pluckerUGFast_of_chunk cMF_refit40_6_v root_refit40_6_v cm_refit40_6_v rl_refit40_6_v
  rw [show 29 + 129 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, refit40_6_v_0]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, refit40_6_v_1]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, refit40_6_v_2]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, refit40_6_v_3]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, refit40_6_v_4]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, refit40_6_v_5]
  exact refit40_6_v_6
private def cML_refit40_6_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_refit40_6_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207]
private theorem cMF_refit40_6_u : cFastB 29 29 10 129 29 29 = 220 := by decide +kernel
private theorem root_refit40_6_u : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_refit40_6_u : buildCMid 29 29 10 129 (nmin (100 + 1) 29) 0 = cML_refit40_6_u := by decide +kernel
private theorem rl_refit40_6_u : buildRInf 9 220 200 1 = rIL_refit40_6_u := by decide +kernel
private theorem refit40_6_u_0 : pluckerChunk 100 29 29 10 129 9 14 cML_refit40_6_u rIL_refit40_6_u 220 26 132 0 0 = (137019, 1629470) := by decide +kernel
private theorem refit40_6_u_1 : pluckerChunk 100 29 29 10 129 9 14 cML_refit40_6_u rIL_refit40_6_u 220 26 106 137019 1629470 = (496375, 9688243) := by decide +kernel
private theorem refit40_6_u_2 : pluckerChunk 100 29 29 10 129 9 14 cML_refit40_6_u rIL_refit40_6_u 220 26 80 496375 9688243 = (712851, 19964847) := by decide +kernel
private theorem refit40_6_u_3 : pluckerChunk 100 29 29 10 129 9 14 cML_refit40_6_u rIL_refit40_6_u 220 26 54 712851 19964847 = (782387, 24911898) := by decide +kernel
private theorem refit40_6_u_4 : pluckerChunk 100 29 29 10 129 9 14 cML_refit40_6_u rIL_refit40_6_u 220 26 28 782387 24911898 = (782938, 24963207) := by decide +kernel
private theorem refit40_6_u_5 : pluckerChunk 100 29 29 10 129 9 14 cML_refit40_6_u rIL_refit40_6_u 220 26 2 782938 24963207 = (782938, 24963207) := by decide +kernel
private theorem refit40_6_u_6 : pluckerChunk 100 29 29 10 129 9 14 cML_refit40_6_u rIL_refit40_6_u 220 2 0 782938 24963207 = (782938, 24963207) := by decide +kernel
private theorem refit40_6_u : pluckerUGFast 100 29 29 10 129 9 = (782938, 24963207) := by
  apply pluckerUGFast_of_chunk cMF_refit40_6_u root_refit40_6_u cm_refit40_6_u rl_refit40_6_u
  rw [show 29 + 129 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, refit40_6_u_0]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, refit40_6_u_1]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, refit40_6_u_2]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, refit40_6_u_3]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, refit40_6_u_4]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, refit40_6_u_5]
  exact refit40_6_u_6
theorem refit40_6_checked3101_3200 : proved 3101 3200 refit40_6 := by
  change skewCheck 3101 3200 8500000 9 ⟨73,100,29,29,10,8,114⟩ = true
  exact skewCheck_of_vals refit40_6_stats refit40_6_rank refit40_6_u refit40_6_v (by decide +kernel)

def refit40_7 : Device := ⟨⟨63,86,25,25,9,6,115⟩, 25000, 8⟩
private theorem refit40_7_stats : triStatsFast 86 25 25 9 = (12665, 621010, 197530) := by decide +kernel
private theorem refit40_7_rank_0 : triRankChunk 63 25 25 9 70 17 0 = 191404 := by decide +kernel
private theorem refit40_7_rank_1 : triRankChunk 63 25 25 9 17 0 191404 = 236749 := by decide +kernel
private theorem refit40_7_rank : triRankFastB 63 86 25 25 9 = 236749 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, refit40_7_rank_0]
  exact refit40_7_rank_1
private def cML_refit40_7_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_refit40_7_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162]
private theorem cMF_refit40_7_v : cFastB 25 25 9 111 25 25 = 170 := by decide +kernel
private theorem root_refit40_7_v : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_refit40_7_v : buildCMid 25 25 9 111 (nmin (86 + 1) 25) 0 = cML_refit40_7_v := by decide +kernel
private theorem rl_refit40_7_v : buildRInf 6 170 200 1 = rIL_refit40_7_v := by decide +kernel
private theorem refit40_7_v_0 : pluckerChunk 86 25 25 9 111 6 13 cML_refit40_7_v rIL_refit40_7_v 170 26 110 0 0 = (116640, 1045220) := by decide +kernel
private theorem refit40_7_v_1 : pluckerChunk 86 25 25 9 111 6 13 cML_refit40_7_v rIL_refit40_7_v 170 26 84 116640 1045220 = (345704, 6029565) := by decide +kernel
private theorem refit40_7_v_2 : pluckerChunk 86 25 25 9 111 6 13 cML_refit40_7_v rIL_refit40_7_v 170 26 58 345704 6029565 = (460208, 11374918) := by decide +kernel
private theorem refit40_7_v_3 : pluckerChunk 86 25 25 9 111 6 13 cML_refit40_7_v rIL_refit40_7_v 170 26 32 460208 11374918 = (475934, 12438695) := by decide +kernel
private theorem refit40_7_v_4 : pluckerChunk 86 25 25 9 111 6 13 cML_refit40_7_v rIL_refit40_7_v 170 26 6 475934 12438695 = (475934, 12438695) := by decide +kernel
private theorem refit40_7_v_5 : pluckerChunk 86 25 25 9 111 6 13 cML_refit40_7_v rIL_refit40_7_v 170 6 0 475934 12438695 = (475934, 12438695) := by decide +kernel
private theorem refit40_7_v : pluckerUGFast 86 25 25 9 111 6 = (475934, 12438695) := by
  apply pluckerUGFast_of_chunk cMF_refit40_7_v root_refit40_7_v cm_refit40_7_v rl_refit40_7_v
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, refit40_7_v_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, refit40_7_v_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, refit40_7_v_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, refit40_7_v_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, refit40_7_v_4]
  exact refit40_7_v_5
private def cML_refit40_7_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_refit40_7_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_refit40_7_u : cFastB 25 25 9 111 25 25 = 170 := by decide +kernel
private theorem root_refit40_7_u : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_refit40_7_u : buildCMid 25 25 9 111 (nmin (86 + 1) 25) 0 = cML_refit40_7_u := by decide +kernel
private theorem rl_refit40_7_u : buildRInf 8 170 200 1 = rIL_refit40_7_u := by decide +kernel
private theorem refit40_7_u_0 : pluckerChunk 86 25 25 9 111 8 13 cML_refit40_7_u rIL_refit40_7_u 170 26 110 0 0 = (113250, 1241480) := by decide +kernel
private theorem refit40_7_u_1 : pluckerChunk 86 25 25 9 111 8 13 cML_refit40_7_u rIL_refit40_7_u 170 26 84 113250 1241480 = (331427, 6516788) := by decide +kernel
private theorem refit40_7_u_2 : pluckerChunk 86 25 25 9 111 8 13 cML_refit40_7_u rIL_refit40_7_u 170 26 58 331427 6516788 = (434777, 11587892) := by decide +kernel
private theorem refit40_7_u_3 : pluckerChunk 86 25 25 9 111 8 13 cML_refit40_7_u rIL_refit40_7_u 170 26 32 434777 11587892 = (445227, 12316572) := by decide +kernel
private theorem refit40_7_u_4 : pluckerChunk 86 25 25 9 111 8 13 cML_refit40_7_u rIL_refit40_7_u 170 26 6 445227 12316572 = (445227, 12316572) := by decide +kernel
private theorem refit40_7_u_5 : pluckerChunk 86 25 25 9 111 8 13 cML_refit40_7_u rIL_refit40_7_u 170 6 0 445227 12316572 = (445227, 12316572) := by decide +kernel
private theorem refit40_7_u : pluckerUGFast 86 25 25 9 111 8 = (445227, 12316572) := by
  apply pluckerUGFast_of_chunk cMF_refit40_7_u root_refit40_7_u cm_refit40_7_u rl_refit40_7_u
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, refit40_7_u_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, refit40_7_u_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, refit40_7_u_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, refit40_7_u_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, refit40_7_u_4]
  exact refit40_7_u_5
theorem refit40_7_checked3101_3200 : proved 3101 3200 refit40_7 := by
  change skewCheck 3101 3200 25000 8 ⟨63,86,25,25,9,6,115⟩ = true
  exact skewCheck_of_vals refit40_7_stats refit40_7_rank refit40_7_u refit40_7_v (by decide +kernel)


end Koala7039.Projection.Cases
