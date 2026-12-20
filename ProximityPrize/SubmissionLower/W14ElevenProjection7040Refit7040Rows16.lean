import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows15
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refit40_106 : Device := ⟨⟨90,123,37,37,16,18,93⟩, 257, 2⟩
private theorem refit40_106_stats : triStatsFast 123 37 37 16 = (39457, 2779568, 935493) := by decide +kernel
private theorem refit40_106_rank_0 : triRankChunk 90 37 37 16 70 54 0 = 308149 := by decide +kernel
private theorem refit40_106_rank_1 : triRankChunk 90 37 37 16 54 0 308149 = 1040441 := by decide +kernel
private theorem refit40_106_rank : triRankFastB 90 123 37 37 16 = 1040441 := by
  apply triRankFastB_of_chunk
  rw [show 123 + 1 = 70 + 54 by decide, triRankChunk_add, Nat.zero_add, refit40_106_rank_0]
  exact refit40_106_rank_1
private def cML_refit40_106_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 254, 269, 283, 296, 308, 319, 329, 338, 346, 353, 359, 364, 368, 371, 373]
private def rIL_refit40_106_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357]
private theorem cMF_refit40_106_v : cFastB 37 37 16 160 37 37 = 374 := by decide +kernel
private theorem root_refit40_106_v : Nat.sqrt 374 = 19 := by decide +kernel
private theorem cm_refit40_106_v : buildCMid 37 37 16 160 (nmin (123 + 1) 37) 0 = cML_refit40_106_v := by decide +kernel
private theorem rl_refit40_106_v : buildRInf 18 374 200 1 = rIL_refit40_106_v := by decide +kernel
private theorem refit40_106_v_0 : pluckerChunk 123 37 37 16 160 18 19 cML_refit40_106_v rIL_refit40_106_v 374 26 171 0 0 = (162302, 3382966) := by decide +kernel
private theorem refit40_106_v_1 : pluckerChunk 123 37 37 16 160 18 19 cML_refit40_106_v rIL_refit40_106_v 374 26 145 162302 3382966 = (844430, 21906512) := by decide +kernel
private theorem refit40_106_v_2 : pluckerChunk 123 37 37 16 160 18 19 cML_refit40_106_v rIL_refit40_106_v 374 26 119 844430 21906512 = (1378366, 48546541) := by decide +kernel
private theorem refit40_106_v_3 : pluckerChunk 123 37 37 16 160 18 19 cML_refit40_106_v rIL_refit40_106_v 374 26 93 1378366 48546541 = (1659478, 69704880) := by decide +kernel
private theorem refit40_106_v_4 : pluckerChunk 123 37 37 16 160 18 19 cML_refit40_106_v rIL_refit40_106_v 374 26 67 1659478 69704880 = (1712041, 74845566) := by decide +kernel
private theorem refit40_106_v_5 : pluckerChunk 123 37 37 16 160 18 19 cML_refit40_106_v rIL_refit40_106_v 374 26 41 1712041 74845566 = (1712041, 74845566) := by decide +kernel
private theorem refit40_106_v_6 : pluckerChunk 123 37 37 16 160 18 19 cML_refit40_106_v rIL_refit40_106_v 374 26 15 1712041 74845566 = (1712041, 74845566) := by decide +kernel
private theorem refit40_106_v_7 : pluckerChunk 123 37 37 16 160 18 19 cML_refit40_106_v rIL_refit40_106_v 374 15 0 1712041 74845566 = (1712041, 74845566) := by decide +kernel
private theorem refit40_106_v : pluckerUGFast 123 37 37 16 160 18 = (1712041, 74845566) := by
  apply pluckerUGFast_of_chunk cMF_refit40_106_v root_refit40_106_v cm_refit40_106_v rl_refit40_106_v
  rw [show 37 + 160 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, refit40_106_v_0]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, refit40_106_v_1]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, refit40_106_v_2]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refit40_106_v_3]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refit40_106_v_4]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refit40_106_v_5]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refit40_106_v_6]
  exact refit40_106_v_7
private def cML_refit40_106_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 254, 269, 283, 296, 308, 319, 329, 338, 346, 353, 359, 364, 368, 371, 373]
private def rIL_refit40_106_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371]
private theorem cMF_refit40_106_u : cFastB 37 37 16 160 37 37 = 374 := by decide +kernel
private theorem root_refit40_106_u : Nat.sqrt 374 = 19 := by decide +kernel
private theorem cm_refit40_106_u : buildCMid 37 37 16 160 (nmin (123 + 1) 37) 0 = cML_refit40_106_u := by decide +kernel
private theorem rl_refit40_106_u : buildRInf 2 374 200 1 = rIL_refit40_106_u := by decide +kernel
private theorem refit40_106_u_0 : pluckerChunk 123 37 37 16 160 2 19 cML_refit40_106_u rIL_refit40_106_u 374 26 171 0 0 = (189966, 919302) := by decide +kernel
private theorem refit40_106_u_1 : pluckerChunk 123 37 37 16 160 2 19 cML_refit40_106_u rIL_refit40_106_u 374 26 145 189966 919302 = (1027440, 8723121) := by decide +kernel
private theorem refit40_106_u_2 : pluckerChunk 123 37 37 16 160 2 19 cML_refit40_106_u rIL_refit40_106_u 374 26 119 1027440 8723121 = (1780226, 29319932) := by decide +kernel
private theorem refit40_106_u_3 : pluckerChunk 123 37 37 16 160 2 19 cML_refit40_106_u rIL_refit40_106_u 374 26 93 1780226 29319932 = (2282312, 55764415) := by decide +kernel
private theorem refit40_106_u_4 : pluckerChunk 123 37 37 16 160 2 19 cML_refit40_106_u rIL_refit40_106_u 374 26 67 2282312 55764415 = (2531914, 75102508) := by decide +kernel
private theorem refit40_106_u_5 : pluckerChunk 123 37 37 16 160 2 19 cML_refit40_106_u rIL_refit40_106_u 374 26 41 2531914 75102508 = (2575425, 79419057) := by decide +kernel
private theorem refit40_106_u_6 : pluckerChunk 123 37 37 16 160 2 19 cML_refit40_106_u rIL_refit40_106_u 374 26 15 2575425 79419057 = (2575425, 79419057) := by decide +kernel
private theorem refit40_106_u_7 : pluckerChunk 123 37 37 16 160 2 19 cML_refit40_106_u rIL_refit40_106_u 374 15 0 2575425 79419057 = (2575425, 79419057) := by decide +kernel
private theorem refit40_106_u : pluckerUGFast 123 37 37 16 160 2 = (2575425, 79419057) := by
  apply pluckerUGFast_of_chunk cMF_refit40_106_u root_refit40_106_u cm_refit40_106_u rl_refit40_106_u
  rw [show 37 + 160 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, refit40_106_u_0]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, refit40_106_u_1]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, refit40_106_u_2]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refit40_106_u_3]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refit40_106_u_4]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refit40_106_u_5]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refit40_106_u_6]
  exact refit40_106_u_7
theorem refit40_106_checked3101_3200 : proved 3101 3200 refit40_106 := by
  change skewCheck 3101 3200 257 2 ⟨90,123,37,37,16,18,93⟩ = true
  exact skewCheck_of_vals refit40_106_stats refit40_106_rank refit40_106_u refit40_106_v (by decide +kernel)

def refit40_107 : Device := ⟨⟨63,86,25,25,9,8,86⟩, 257, 2⟩
private theorem refit40_107_stats : triStatsFast 86 25 25 9 = (12665, 621010, 197530) := by decide +kernel
private theorem refit40_107_rank_0 : triRankChunk 63 25 25 9 70 17 0 = 191404 := by decide +kernel
private theorem refit40_107_rank_1 : triRankChunk 63 25 25 9 17 0 191404 = 236749 := by decide +kernel
private theorem refit40_107_rank : triRankFastB 63 86 25 25 9 = 236749 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, refit40_107_rank_0]
  exact refit40_107_rank_1
private def cML_refit40_107_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_refit40_107_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_refit40_107_v : cFastB 25 25 9 111 25 25 = 170 := by decide +kernel
private theorem root_refit40_107_v : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_refit40_107_v : buildCMid 25 25 9 111 (nmin (86 + 1) 25) 0 = cML_refit40_107_v := by decide +kernel
private theorem rl_refit40_107_v : buildRInf 8 170 200 1 = rIL_refit40_107_v := by decide +kernel
private theorem refit40_107_v_0 : pluckerChunk 86 25 25 9 111 8 13 cML_refit40_107_v rIL_refit40_107_v 170 26 110 0 0 = (113250, 1241480) := by decide +kernel
private theorem refit40_107_v_1 : pluckerChunk 86 25 25 9 111 8 13 cML_refit40_107_v rIL_refit40_107_v 170 26 84 113250 1241480 = (331427, 6516788) := by decide +kernel
private theorem refit40_107_v_2 : pluckerChunk 86 25 25 9 111 8 13 cML_refit40_107_v rIL_refit40_107_v 170 26 58 331427 6516788 = (434777, 11587892) := by decide +kernel
private theorem refit40_107_v_3 : pluckerChunk 86 25 25 9 111 8 13 cML_refit40_107_v rIL_refit40_107_v 170 26 32 434777 11587892 = (445227, 12316572) := by decide +kernel
private theorem refit40_107_v_4 : pluckerChunk 86 25 25 9 111 8 13 cML_refit40_107_v rIL_refit40_107_v 170 26 6 445227 12316572 = (445227, 12316572) := by decide +kernel
private theorem refit40_107_v_5 : pluckerChunk 86 25 25 9 111 8 13 cML_refit40_107_v rIL_refit40_107_v 170 6 0 445227 12316572 = (445227, 12316572) := by decide +kernel
private theorem refit40_107_v : pluckerUGFast 86 25 25 9 111 8 = (445227, 12316572) := by
  apply pluckerUGFast_of_chunk cMF_refit40_107_v root_refit40_107_v cm_refit40_107_v rl_refit40_107_v
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, refit40_107_v_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, refit40_107_v_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, refit40_107_v_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, refit40_107_v_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, refit40_107_v_4]
  exact refit40_107_v_5
private def cML_refit40_107_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_refit40_107_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160]
private theorem cMF_refit40_107_u : cFastB 25 25 9 111 25 25 = 170 := by decide +kernel
private theorem root_refit40_107_u : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_refit40_107_u : buildCMid 25 25 9 111 (nmin (86 + 1) 25) 0 = cML_refit40_107_u := by decide +kernel
private theorem rl_refit40_107_u : buildRInf 2 170 200 1 = rIL_refit40_107_u := by decide +kernel
private theorem refit40_107_u_0 : pluckerChunk 86 25 25 9 111 2 13 cML_refit40_107_u rIL_refit40_107_u 170 26 110 0 0 = (123440, 610634) := by decide +kernel
private theorem refit40_107_u_1 : pluckerChunk 86 25 25 9 111 2 13 cML_refit40_107_u rIL_refit40_107_u 170 26 84 123440 610634 = (379500, 4664879) := by decide +kernel
private theorem refit40_107_u_2 : pluckerChunk 86 25 25 9 111 2 13 cML_refit40_107_u rIL_refit40_107_u 170 26 58 379500 4664879 = (523514, 10454702) := by decide +kernel
private theorem refit40_107_u_3 : pluckerChunk 86 25 25 9 111 2 13 cML_refit40_107_u rIL_refit40_107_u 170 26 32 523514 10454702 = (558732, 12654250) := by decide +kernel
private theorem refit40_107_u_4 : pluckerChunk 86 25 25 9 111 2 13 cML_refit40_107_u rIL_refit40_107_u 170 26 6 558732 12654250 = (558742, 12655095) := by decide +kernel
private theorem refit40_107_u_5 : pluckerChunk 86 25 25 9 111 2 13 cML_refit40_107_u rIL_refit40_107_u 170 6 0 558742 12655095 = (558742, 12655095) := by decide +kernel
private theorem refit40_107_u : pluckerUGFast 86 25 25 9 111 2 = (558742, 12655095) := by
  apply pluckerUGFast_of_chunk cMF_refit40_107_u root_refit40_107_u cm_refit40_107_u rl_refit40_107_u
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, refit40_107_u_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, refit40_107_u_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, refit40_107_u_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, refit40_107_u_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, refit40_107_u_4]
  exact refit40_107_u_5
theorem refit40_107_checked3101_3200 : proved 3101 3200 refit40_107 := by
  change skewCheck 3101 3200 257 2 ⟨63,86,25,25,9,8,86⟩ = true
  exact skewCheck_of_vals refit40_107_stats refit40_107_rank refit40_107_u refit40_107_v (by decide +kernel)

def refit40_108 : Device := ⟨⟨54,74,22,22,8,6,88⟩, 257, 2⟩
private theorem refit40_108_stats : triStatsFast 74 22 22 8 = (8640, 365490, 118500) := by decide +kernel
private theorem refit40_108_rank_0 : triRankChunk 54 22 22 8 70 5 0 = 135734 := by decide +kernel
private theorem refit40_108_rank_1 : triRankChunk 54 22 22 8 5 0 135734 = 137519 := by decide +kernel
private theorem refit40_108_rank : triRankFastB 54 74 22 22 8 = 137519 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, refit40_108_rank_0]
  exact refit40_108_rank_1
private def cML_refit40_108_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_refit40_108_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133]
private theorem cMF_refit40_108_v : cFastB 22 22 8 96 22 22 = 135 := by decide +kernel
private theorem root_refit40_108_v : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_refit40_108_v : buildCMid 22 22 8 96 (nmin (74 + 1) 22) 0 = cML_refit40_108_v := by decide +kernel
private theorem rl_refit40_108_v : buildRInf 6 135 200 1 = rIL_refit40_108_v := by decide +kernel
private theorem refit40_108_v_0 : pluckerChunk 74 22 22 8 96 6 11 cML_refit40_108_v rIL_refit40_108_v 135 26 92 0 0 = (91189, 850229) := by decide +kernel
private theorem refit40_108_v_1 : pluckerChunk 74 22 22 8 96 6 11 cML_refit40_108_v rIL_refit40_108_v 135 26 66 91189 850229 = (226250, 4120871) := by decide +kernel
private theorem refit40_108_v_2 : pluckerChunk 74 22 22 8 96 6 11 cML_refit40_108_v rIL_refit40_108_v 135 26 40 226250 4120871 = (270693, 6238827) := by decide +kernel
private theorem refit40_108_v_3 : pluckerChunk 74 22 22 8 96 6 11 cML_refit40_108_v rIL_refit40_108_v 135 26 14 270693 6238827 = (270992, 6259276) := by decide +kernel
private theorem refit40_108_v_4 : pluckerChunk 74 22 22 8 96 6 11 cML_refit40_108_v rIL_refit40_108_v 135 14 0 270992 6259276 = (270992, 6259276) := by decide +kernel
private theorem refit40_108_v : pluckerUGFast 74 22 22 8 96 6 = (270992, 6259276) := by
  apply pluckerUGFast_of_chunk cMF_refit40_108_v root_refit40_108_v cm_refit40_108_v rl_refit40_108_v
  rw [show 22 + 96 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, refit40_108_v_0]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, refit40_108_v_1]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refit40_108_v_2]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refit40_108_v_3]
  exact refit40_108_v_4
private def cML_refit40_108_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_refit40_108_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_refit40_108_u : cFastB 22 22 8 96 22 22 = 135 := by decide +kernel
private theorem root_refit40_108_u : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_refit40_108_u : buildCMid 22 22 8 96 (nmin (74 + 1) 22) 0 = cML_refit40_108_u := by decide +kernel
private theorem rl_refit40_108_u : buildRInf 2 135 200 1 = rIL_refit40_108_u := by decide +kernel
private theorem refit40_108_u_0 : pluckerChunk 74 22 22 8 96 2 11 cML_refit40_108_u rIL_refit40_108_u 135 26 92 0 0 = (97838, 508054) := by decide +kernel
private theorem refit40_108_u_1 : pluckerChunk 74 22 22 8 96 2 11 cML_refit40_108_u rIL_refit40_108_u 135 26 66 97838 508054 = (254386, 3366968) := by decide +kernel
private theorem refit40_108_u_2 : pluckerChunk 74 22 22 8 96 2 11 cML_refit40_108_u rIL_refit40_108_u 135 26 40 254386 3366968 = (320463, 6159209) := by decide +kernel
private theorem refit40_108_u_3 : pluckerChunk 74 22 22 8 96 2 11 cML_refit40_108_u rIL_refit40_108_u 135 26 14 320463 6159209 = (324250, 6393766) := by decide +kernel
private theorem refit40_108_u_4 : pluckerChunk 74 22 22 8 96 2 11 cML_refit40_108_u rIL_refit40_108_u 135 14 0 324250 6393766 = (324250, 6393766) := by decide +kernel
private theorem refit40_108_u : pluckerUGFast 74 22 22 8 96 2 = (324250, 6393766) := by
  apply pluckerUGFast_of_chunk cMF_refit40_108_u root_refit40_108_u cm_refit40_108_u rl_refit40_108_u
  rw [show 22 + 96 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, refit40_108_u_0]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, refit40_108_u_1]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refit40_108_u_2]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refit40_108_u_3]
  exact refit40_108_u_4
theorem refit40_108_checked3101_3200 : proved 3101 3200 refit40_108 := by
  change skewCheck 3101 3200 257 2 ⟨54,74,22,22,8,6,88⟩ = true
  exact skewCheck_of_vals refit40_108_stats refit40_108_rank refit40_108_u refit40_108_v (by decide +kernel)

def refit40_109 : Device := ⟨⟨44,60,18,18,7,2,60⟩, 85, 0⟩
private theorem refit40_109_stats : triStatsFast 60 18 18 7 = (4992, 171400, 56384) := by decide +kernel
private theorem refit40_109_rank_0 : triRankChunk 44 18 18 7 61 0 0 = 65271 := by decide +kernel
private theorem refit40_109_rank : triRankFastB 44 60 18 18 7 = 65271 := by
  apply triRankFastB_of_chunk
  exact refit40_109_rank_0
private def cML_refit40_109_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_refit40_109_v : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91]
private theorem cMF_refit40_109_v : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_refit40_109_v : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_refit40_109_v : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_refit40_109_v := by decide +kernel
private theorem rl_refit40_109_v : buildRInf 2 96 200 1 = rIL_refit40_109_v := by decide +kernel
private theorem refit40_109_v_0 : pluckerChunk 60 18 18 7 78 2 9 cML_refit40_109_v rIL_refit40_109_v 96 26 70 0 0 = (65167, 383609) := by decide +kernel
private theorem refit40_109_v_1 : pluckerChunk 60 18 18 7 78 2 9 cML_refit40_109_v rIL_refit40_109_v 96 26 44 65167 383609 = (136482, 1916218) := by decide +kernel
private theorem refit40_109_v_2 : pluckerChunk 60 18 18 7 78 2 9 cML_refit40_109_v rIL_refit40_109_v 96 26 18 136482 1916218 = (148893, 2441401) := by decide +kernel
private theorem refit40_109_v_3 : pluckerChunk 60 18 18 7 78 2 9 cML_refit40_109_v rIL_refit40_109_v 96 18 0 148893 2441401 = (148893, 2441401) := by decide +kernel
private theorem refit40_109_v : pluckerUGFast 60 18 18 7 78 2 = (148893, 2441401) := by
  apply pluckerUGFast_of_chunk cMF_refit40_109_v root_refit40_109_v cm_refit40_109_v rl_refit40_109_v
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, refit40_109_v_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, refit40_109_v_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, refit40_109_v_2]
  exact refit40_109_v_3
private def cML_refit40_109_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_refit40_109_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_refit40_109_u : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_refit40_109_u : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_refit40_109_u : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_refit40_109_u := by decide +kernel
private theorem rl_refit40_109_u : buildRInf 0 96 200 1 = rIL_refit40_109_u := by decide +kernel
private theorem refit40_109_u_0 : pluckerChunk 60 18 18 7 78 0 9 cML_refit40_109_u rIL_refit40_109_u 96 26 70 0 0 = (68546, 239389) := by decide +kernel
private theorem refit40_109_u_1 : pluckerChunk 60 18 18 7 78 0 9 cML_refit40_109_u rIL_refit40_109_u 96 26 44 68546 239389 = (150859, 1666510) := by decide +kernel
private theorem refit40_109_u_2 : pluckerChunk 60 18 18 7 78 0 9 cML_refit40_109_u rIL_refit40_109_u 96 26 18 150859 1666510 = (171250, 2463168) := by decide +kernel
private theorem refit40_109_u_3 : pluckerChunk 60 18 18 7 78 0 9 cML_refit40_109_u rIL_refit40_109_u 96 18 0 171250 2463168 = (171250, 2463168) := by decide +kernel
private theorem refit40_109_u : pluckerUGFast 60 18 18 7 78 0 = (171250, 2463168) := by
  apply pluckerUGFast_of_chunk cMF_refit40_109_u root_refit40_109_u cm_refit40_109_u rl_refit40_109_u
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, refit40_109_u_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, refit40_109_u_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, refit40_109_u_2]
  exact refit40_109_u_3
theorem refit40_109_checked3101_3200 : proved 3101 3200 refit40_109 := by
  change skewCheck 3101 3200 85 0 ⟨44,60,18,18,7,2,60⟩ = true
  exact skewCheck_of_vals refit40_109_stats refit40_109_rank refit40_109_u refit40_109_v (by decide +kernel)

def refit40_110 : Device := ⟨⟨37,50,15,15,6,1,63⟩, 85, 0⟩
private theorem refit40_110_stats : triStatsFast 50 15 15 6 = (3045, 87115, 28679) := by decide +kernel
private theorem refit40_110_rank_0 : triRankChunk 37 15 15 6 51 0 0 = 33998 := by decide +kernel
private theorem refit40_110_rank : triRankFastB 37 50 15 15 6 = 33998 := by
  apply triRankFastB_of_chunk
  exact refit40_110_rank_0
private def cML_refit40_110_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_refit40_110_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_refit40_110_v : cFastB 15 15 6 65 15 15 = 70 := by decide +kernel
private theorem root_refit40_110_v : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_refit40_110_v : buildCMid 15 15 6 65 (nmin (50 + 1) 15) 0 = cML_refit40_110_v := by decide +kernel
private theorem rl_refit40_110_v : buildRInf 1 70 200 1 = rIL_refit40_110_v := by decide +kernel
private theorem refit40_110_v_0 : pluckerChunk 50 15 15 6 65 1 8 cML_refit40_110_v rIL_refit40_110_v 70 26 54 0 0 = (43996, 240481) := by decide +kernel
private theorem refit40_110_v_1 : pluckerChunk 50 15 15 6 65 1 8 cML_refit40_110_v rIL_refit40_110_v 70 26 28 43996 240481 = (78216, 982435) := by decide +kernel
private theorem refit40_110_v_2 : pluckerChunk 50 15 15 6 65 1 8 cML_refit40_110_v rIL_refit40_110_v 70 26 2 78216 982435 = (79842, 1048454) := by decide +kernel
private theorem refit40_110_v_3 : pluckerChunk 50 15 15 6 65 1 8 cML_refit40_110_v rIL_refit40_110_v 70 2 0 79842 1048454 = (79842, 1048454) := by decide +kernel
private theorem refit40_110_v : pluckerUGFast 50 15 15 6 65 1 = (79842, 1048454) := by
  apply pluckerUGFast_of_chunk cMF_refit40_110_v root_refit40_110_v cm_refit40_110_v rl_refit40_110_v
  rw [show 15 + 65 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, refit40_110_v_0]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, refit40_110_v_1]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, refit40_110_v_2]
  exact refit40_110_v_3
private def cML_refit40_110_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_refit40_110_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_refit40_110_u : cFastB 15 15 6 65 15 15 = 70 := by decide +kernel
private theorem root_refit40_110_u : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_refit40_110_u : buildCMid 15 15 6 65 (nmin (50 + 1) 15) 0 = cML_refit40_110_u := by decide +kernel
private theorem rl_refit40_110_u : buildRInf 0 70 200 1 = rIL_refit40_110_u := by decide +kernel
private theorem refit40_110_u_0 : pluckerChunk 50 15 15 6 65 0 8 cML_refit40_110_u rIL_refit40_110_u 70 26 54 0 0 = (45648, 186779) := by decide +kernel
private theorem refit40_110_u_1 : pluckerChunk 50 15 15 6 65 0 8 cML_refit40_110_u rIL_refit40_110_u 70 26 28 45648 186779 = (84196, 942066) := by decide +kernel
private theorem refit40_110_u_2 : pluckerChunk 50 15 15 6 65 0 8 cML_refit40_110_u rIL_refit40_110_u 70 26 2 84196 942066 = (87073, 1053461) := by decide +kernel
private theorem refit40_110_u_3 : pluckerChunk 50 15 15 6 65 0 8 cML_refit40_110_u rIL_refit40_110_u 70 2 0 87073 1053461 = (87073, 1053461) := by decide +kernel
private theorem refit40_110_u : pluckerUGFast 50 15 15 6 65 0 = (87073, 1053461) := by
  apply pluckerUGFast_of_chunk cMF_refit40_110_u root_refit40_110_u cm_refit40_110_u rl_refit40_110_u
  rw [show 15 + 65 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, refit40_110_u_0]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, refit40_110_u_1]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, refit40_110_u_2]
  exact refit40_110_u_3
theorem refit40_110_checked3101_3200 : proved 3101 3200 refit40_110 := by
  change skewCheck 3101 3200 85 0 ⟨37,50,15,15,6,1,63⟩ = true
  exact skewCheck_of_vals refit40_110_stats refit40_110_rank refit40_110_u refit40_110_v (by decide +kernel)

def refit40_111 : Device := ⟨⟨34,47,13,13,5,1,100⟩, 85, 0⟩
private theorem refit40_111_stats : triStatsFast 47 13 13 5 = (2241, 59688, 18199) := by decide +kernel
private theorem refit40_111_rank_0 : triRankChunk 34 13 13 5 48 0 0 = 22665 := by decide +kernel
private theorem refit40_111_rank : triRankFastB 34 47 13 13 5 = 22665 := by
  apply triRankFastB_of_chunk
  exact refit40_111_rank_0
private def cML_refit40_111_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_refit40_111_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem cMF_refit40_111_v : cFastB 13 13 5 60 13 13 = 54 := by decide +kernel
private theorem root_refit40_111_v : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_refit40_111_v : buildCMid 13 13 5 60 (nmin (47 + 1) 13) 0 = cML_refit40_111_v := by decide +kernel
private theorem rl_refit40_111_v : buildRInf 1 54 200 1 = rIL_refit40_111_v := by decide +kernel
private theorem refit40_111_v_0 : pluckerChunk 47 13 13 5 60 1 7 cML_refit40_111_v rIL_refit40_111_v 54 26 47 0 0 = (33784, 209140) := by decide +kernel
private theorem refit40_111_v_1 : pluckerChunk 47 13 13 5 60 1 7 cML_refit40_111_v rIL_refit40_111_v 54 26 21 33784 209140 = (54234, 682389) := by decide +kernel
private theorem refit40_111_v_2 : pluckerChunk 47 13 13 5 60 1 7 cML_refit40_111_v rIL_refit40_111_v 54 21 0 54234 682389 = (54489, 693045) := by decide +kernel
private theorem refit40_111_v : pluckerUGFast 47 13 13 5 60 1 = (54489, 693045) := by
  apply pluckerUGFast_of_chunk cMF_refit40_111_v root_refit40_111_v cm_refit40_111_v rl_refit40_111_v
  rw [show 13 + 60 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, refit40_111_v_0]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, refit40_111_v_1]
  exact refit40_111_v_2
private def cML_refit40_111_u : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_refit40_111_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_refit40_111_u : cFastB 13 13 5 60 13 13 = 54 := by decide +kernel
private theorem root_refit40_111_u : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_refit40_111_u : buildCMid 13 13 5 60 (nmin (47 + 1) 13) 0 = cML_refit40_111_u := by decide +kernel
private theorem rl_refit40_111_u : buildRInf 0 54 200 1 = rIL_refit40_111_u := by decide +kernel
private theorem refit40_111_u_0 : pluckerChunk 47 13 13 5 60 0 7 cML_refit40_111_u rIL_refit40_111_u 54 26 47 0 0 = (35302, 166186) := by decide +kernel
private theorem refit40_111_u_1 : pluckerChunk 47 13 13 5 60 0 7 cML_refit40_111_u rIL_refit40_111_u 54 26 21 35302 166186 = (58960, 669347) := by decide +kernel
private theorem refit40_111_u_2 : pluckerChunk 47 13 13 5 60 0 7 cML_refit40_111_u rIL_refit40_111_u 54 21 0 58960 669347 = (59648, 696734) := by decide +kernel
private theorem refit40_111_u : pluckerUGFast 47 13 13 5 60 0 = (59648, 696734) := by
  apply pluckerUGFast_of_chunk cMF_refit40_111_u root_refit40_111_u cm_refit40_111_u rl_refit40_111_u
  rw [show 13 + 60 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, refit40_111_u_0]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, refit40_111_u_1]
  exact refit40_111_u_2
theorem refit40_111_checked3101_3200 : proved 3101 3200 refit40_111 := by
  change skewCheck 3101 3200 85 0 ⟨34,47,13,13,5,1,100⟩ = true
  exact skewCheck_of_vals refit40_111_stats refit40_111_rank refit40_111_u refit40_111_v (by decide +kernel)

def refit40_112 : Device := ⟨⟨31,42,12,12,5,0,68⟩, 85, 0⟩
private theorem refit40_112_stats : triStatsFast 42 12 12 5 = (1776, 42428, 13409) := by decide +kernel
private theorem refit40_112_rank_0 : triRankChunk 31 12 12 5 43 0 0 = 16755 := by decide +kernel
private theorem refit40_112_rank : triRankFastB 31 42 12 12 5 = 16755 := by
  apply triRankFastB_of_chunk
  exact refit40_112_rank_0
private def cML_refit40_112_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_refit40_112_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_refit40_112_v : cFastB 12 12 5 54 12 12 = 48 := by decide +kernel
private theorem root_refit40_112_v : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_refit40_112_v : buildCMid 12 12 5 54 (nmin (42 + 1) 12) 0 = cML_refit40_112_v := by decide +kernel
private theorem rl_refit40_112_v : buildRInf 0 48 200 1 = rIL_refit40_112_v := by decide +kernel
private theorem refit40_112_v_0 : pluckerChunk 42 12 12 5 54 0 6 cML_refit40_112_v rIL_refit40_112_v 48 26 40 0 0 = (28043, 139483) := by decide +kernel
private theorem refit40_112_v_1 : pluckerChunk 42 12 12 5 54 0 6 cML_refit40_112_v rIL_refit40_112_v 48 26 14 28043 139483 = (42404, 440623) := by decide +kernel
private theorem refit40_112_v_2 : pluckerChunk 42 12 12 5 54 0 6 cML_refit40_112_v rIL_refit40_112_v 48 14 0 42404 440623 = (42428, 441579) := by decide +kernel
private theorem refit40_112_v : pluckerUGFast 42 12 12 5 54 0 = (42428, 441579) := by
  apply pluckerUGFast_of_chunk cMF_refit40_112_v root_refit40_112_v cm_refit40_112_v rl_refit40_112_v
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refit40_112_v_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refit40_112_v_1]
  exact refit40_112_v_2
theorem refit40_112_checked3101_3200 : proved 3101 3200 refit40_112 := by
  change skewCheck 3101 3200 85 0 ⟨31,42,12,12,5,0,68⟩ = true
  exact skewCheck_of_vals refit40_112_stats refit40_112_rank refit40_112_v refit40_112_v (by decide +kernel)


end Koala7039.Projection.Cases
