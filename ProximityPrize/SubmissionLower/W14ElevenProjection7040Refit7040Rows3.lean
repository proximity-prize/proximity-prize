import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows2
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refit40_15 : Device := ⟨⟨67,92,26,26,9,11,283⟩, 25000, 9⟩
private theorem refit40_15_stats : triStatsFast 92 26 26 9 = (14400, 752835, 232470) := by decide +kernel
private theorem refit40_15_rank_0 : triRankChunk 67 26 26 9 70 23 0 = 192570 := by decide +kernel
private theorem refit40_15_rank_1 : triRankChunk 67 26 26 9 23 0 192570 = 285270 := by decide +kernel
private theorem refit40_15_rank : triRankFastB 67 92 26 26 9 = 285270 := by
  apply triRankFastB_of_chunk
  rw [show 92 + 1 = 70 + 23 by decide, triRankChunk_add, Nat.zero_add, refit40_15_rank_0]
  exact refit40_15_rank_1
private def cML_refit40_15_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_refit40_15_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163]
private theorem cMF_refit40_15_v : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem root_refit40_15_v : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_refit40_15_v : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_refit40_15_v := by decide +kernel
private theorem rl_refit40_15_v : buildRInf 11 180 200 1 = rIL_refit40_15_v := by decide +kernel
private theorem refit40_15_v_0 : pluckerChunk 92 26 26 9 118 11 13 cML_refit40_15_v rIL_refit40_15_v 180 26 118 0 0 = (118335, 1652015) := by decide +kernel
private theorem refit40_15_v_1 : pluckerChunk 92 26 26 9 118 11 13 cML_refit40_15_v rIL_refit40_15_v 180 26 92 118335 1652015 = (363452, 8209637) := by decide +kernel
private theorem refit40_15_v_2 : pluckerChunk 92 26 26 9 118 11 13 cML_refit40_15_v rIL_refit40_15_v 180 26 66 363452 8209637 = (486900, 14615257) := by decide +kernel
private theorem refit40_15_v_3 : pluckerChunk 92 26 26 9 118 11 13 cML_refit40_15_v rIL_refit40_15_v 180 26 40 486900 14615257 = (504243, 15882417) := by decide +kernel
private theorem refit40_15_v_4 : pluckerChunk 92 26 26 9 118 11 13 cML_refit40_15_v rIL_refit40_15_v 180 26 14 504243 15882417 = (504243, 15882417) := by decide +kernel
private theorem refit40_15_v_5 : pluckerChunk 92 26 26 9 118 11 13 cML_refit40_15_v rIL_refit40_15_v 180 14 0 504243 15882417 = (504243, 15882417) := by decide +kernel
private theorem refit40_15_v : pluckerUGFast 92 26 26 9 118 11 = (504243, 15882417) := by
  apply pluckerUGFast_of_chunk cMF_refit40_15_v root_refit40_15_v cm_refit40_15_v rl_refit40_15_v
  rw [show 26 + 118 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, refit40_15_v_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, refit40_15_v_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, refit40_15_v_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refit40_15_v_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refit40_15_v_4]
  exact refit40_15_v_5
private def cML_refit40_15_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_refit40_15_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171]
private theorem cMF_refit40_15_u : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem root_refit40_15_u : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_refit40_15_u : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_refit40_15_u := by decide +kernel
private theorem rl_refit40_15_u : buildRInf 9 180 200 1 = rIL_refit40_15_u := by decide +kernel
private theorem refit40_15_u_0 : pluckerChunk 92 26 26 9 118 9 13 cML_refit40_15_u rIL_refit40_15_u 180 26 118 0 0 = (121725, 1455755) := by decide +kernel
private theorem refit40_15_u_1 : pluckerChunk 92 26 26 9 118 9 13 cML_refit40_15_u rIL_refit40_15_u 180 26 92 121725 1455755 = (376998, 7738980) := by decide +kernel
private theorem refit40_15_u_2 : pluckerChunk 92 26 26 9 118 9 13 cML_refit40_15_u rIL_refit40_15_u 180 26 66 376998 7738980 = (510690, 14397918) := by decide +kernel
private theorem refit40_15_u_3 : pluckerChunk 92 26 26 9 118 9 13 cML_refit40_15_u rIL_refit40_15_u 180 26 40 510690 14397918 = (533868, 16051702) := by decide +kernel
private theorem refit40_15_u_4 : pluckerChunk 92 26 26 9 118 9 13 cML_refit40_15_u rIL_refit40_15_u 180 26 14 533868 16051702 = (533868, 16051702) := by decide +kernel
private theorem refit40_15_u_5 : pluckerChunk 92 26 26 9 118 9 13 cML_refit40_15_u rIL_refit40_15_u 180 14 0 533868 16051702 = (533868, 16051702) := by decide +kernel
private theorem refit40_15_u : pluckerUGFast 92 26 26 9 118 9 = (533868, 16051702) := by
  apply pluckerUGFast_of_chunk cMF_refit40_15_u root_refit40_15_u cm_refit40_15_u rl_refit40_15_u
  rw [show 26 + 118 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, refit40_15_u_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, refit40_15_u_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, refit40_15_u_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refit40_15_u_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refit40_15_u_4]
  exact refit40_15_u_5
theorem refit40_15_checked3101_3200 : proved 3101 3200 refit40_15 := by
  change skewCheck 3101 3200 25000 9 ⟨67,92,26,26,9,11,283⟩ = true
  exact skewCheck_of_vals refit40_15_stats refit40_15_rank refit40_15_u refit40_15_v (by decide +kernel)

def refit40_16 : Device := ⟨⟨73,100,29,29,10,9,126⟩, 8500000, 9⟩
private theorem refit40_16_stats : triStatsFast 100 29 29 10 = (19030, 1084710, 342540) := by decide +kernel
private theorem refit40_16_rank_0 : triRankChunk 73 29 29 10 70 31 0 = 220879 := by decide +kernel
private theorem refit40_16_rank_1 : triRankChunk 73 29 29 10 31 0 220879 = 409859 := by decide +kernel
private theorem refit40_16_rank : triRankFastB 73 100 29 29 10 = 409859 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, refit40_16_rank_0]
  exact refit40_16_rank_1
private def cML_refit40_16_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_refit40_16_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207]
private theorem cMF_refit40_16_v : cFastB 29 29 10 129 29 29 = 220 := by decide +kernel
private theorem root_refit40_16_v : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_refit40_16_v : buildCMid 29 29 10 129 (nmin (100 + 1) 29) 0 = cML_refit40_16_v := by decide +kernel
private theorem rl_refit40_16_v : buildRInf 9 220 200 1 = rIL_refit40_16_v := by decide +kernel
private theorem refit40_16_v_0 : pluckerChunk 100 29 29 10 129 9 14 cML_refit40_16_v rIL_refit40_16_v 220 26 132 0 0 = (137019, 1629470) := by decide +kernel
private theorem refit40_16_v_1 : pluckerChunk 100 29 29 10 129 9 14 cML_refit40_16_v rIL_refit40_16_v 220 26 106 137019 1629470 = (496375, 9688243) := by decide +kernel
private theorem refit40_16_v_2 : pluckerChunk 100 29 29 10 129 9 14 cML_refit40_16_v rIL_refit40_16_v 220 26 80 496375 9688243 = (712851, 19964847) := by decide +kernel
private theorem refit40_16_v_3 : pluckerChunk 100 29 29 10 129 9 14 cML_refit40_16_v rIL_refit40_16_v 220 26 54 712851 19964847 = (782387, 24911898) := by decide +kernel
private theorem refit40_16_v_4 : pluckerChunk 100 29 29 10 129 9 14 cML_refit40_16_v rIL_refit40_16_v 220 26 28 782387 24911898 = (782938, 24963207) := by decide +kernel
private theorem refit40_16_v_5 : pluckerChunk 100 29 29 10 129 9 14 cML_refit40_16_v rIL_refit40_16_v 220 26 2 782938 24963207 = (782938, 24963207) := by decide +kernel
private theorem refit40_16_v_6 : pluckerChunk 100 29 29 10 129 9 14 cML_refit40_16_v rIL_refit40_16_v 220 2 0 782938 24963207 = (782938, 24963207) := by decide +kernel
private theorem refit40_16_v : pluckerUGFast 100 29 29 10 129 9 = (782938, 24963207) := by
  apply pluckerUGFast_of_chunk cMF_refit40_16_v root_refit40_16_v cm_refit40_16_v rl_refit40_16_v
  rw [show 29 + 129 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, refit40_16_v_0]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, refit40_16_v_1]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, refit40_16_v_2]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, refit40_16_v_3]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, refit40_16_v_4]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, refit40_16_v_5]
  exact refit40_16_v_6
theorem refit40_16_checked3101_3200 : proved 3101 3200 refit40_16 := by
  change skewCheck 3101 3200 8500000 9 ⟨73,100,29,29,10,9,126⟩ = true
  exact skewCheck_of_vals refit40_16_stats refit40_16_rank refit40_16_v refit40_16_v (by decide +kernel)

def refit40_17 : Device := ⟨⟨70,96,28,28,11,19,172⟩, 271, 2⟩
private theorem refit40_17_stats : triStatsFast 96 28 28 11 = (17928, 981846, 317470) := by decide +kernel
private theorem refit40_17_rank_0 : triRankChunk 70 28 28 11 70 27 0 = 224500 := by decide +kernel
private theorem refit40_17_rank_1 : triRankChunk 70 28 28 11 27 0 224500 = 369137 := by decide +kernel
private theorem refit40_17_rank : triRankFastB 70 96 28 28 11 = 369137 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, refit40_17_rank_0]
  exact refit40_17_rank_1
private def cML_refit40_17_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_refit40_17_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem cMF_refit40_17_v : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_refit40_17_v : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_refit40_17_v : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_refit40_17_v := by decide +kernel
private theorem rl_refit40_17_v : buildRInf 19 216 200 1 = rIL_refit40_17_v := by decide +kernel
private theorem refit40_17_v_0 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_17_v rIL_refit40_17_v 216 26 126 0 0 = (113683, 2485907) := by decide +kernel
private theorem refit40_17_v_1 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_17_v rIL_refit40_17_v 216 26 100 113683 2485907 = (388185, 11538697) := by decide +kernel
private theorem refit40_17_v_2 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_17_v rIL_refit40_17_v 216 26 74 388185 11538697 = (519017, 19097448) := by decide +kernel
private theorem refit40_17_v_3 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_17_v rIL_refit40_17_v 216 26 48 519017 19097448 = (532173, 20133206) := by decide +kernel
private theorem refit40_17_v_4 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_17_v rIL_refit40_17_v 216 26 22 532173 20133206 = (532173, 20133206) := by decide +kernel
private theorem refit40_17_v_5 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_17_v rIL_refit40_17_v 216 22 0 532173 20133206 = (532173, 20133206) := by decide +kernel
private theorem refit40_17_v : pluckerUGFast 96 28 28 11 124 19 = (532173, 20133206) := by
  apply pluckerUGFast_of_chunk cMF_refit40_17_v root_refit40_17_v cm_refit40_17_v rl_refit40_17_v
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, refit40_17_v_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, refit40_17_v_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, refit40_17_v_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, refit40_17_v_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, refit40_17_v_4]
  exact refit40_17_v_5
private def cML_refit40_17_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_refit40_17_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201]
private theorem cMF_refit40_17_u : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_refit40_17_u : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_refit40_17_u : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_refit40_17_u := by decide +kernel
private theorem rl_refit40_17_u : buildRInf 2 216 200 1 = rIL_refit40_17_u := by decide +kernel
private theorem refit40_17_u_0 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_17_u rIL_refit40_17_u 216 26 126 0 0 = (143029, 694536) := by decide +kernel
private theorem refit40_17_u_1 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_17_u rIL_refit40_17_u 216 26 100 143029 694536 = (528909, 5879235) := by decide +kernel
private theorem refit40_17_u_2 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_17_u rIL_refit40_17_u 216 26 74 528909 5879235 = (779783, 15172831) := by decide +kernel
private theorem refit40_17_u_3 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_17_u rIL_refit40_17_u 216 26 48 779783 15172831 = (885140, 21634092) := by decide +kernel
private theorem refit40_17_u_4 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_17_u rIL_refit40_17_u 216 26 22 885140 21634092 = (892504, 22233999) := by decide +kernel
private theorem refit40_17_u_5 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_17_u rIL_refit40_17_u 216 22 0 892504 22233999 = (892504, 22233999) := by decide +kernel
private theorem refit40_17_u : pluckerUGFast 96 28 28 11 124 2 = (892504, 22233999) := by
  apply pluckerUGFast_of_chunk cMF_refit40_17_u root_refit40_17_u cm_refit40_17_u rl_refit40_17_u
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, refit40_17_u_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, refit40_17_u_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, refit40_17_u_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, refit40_17_u_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, refit40_17_u_4]
  exact refit40_17_u_5
theorem refit40_17_checked3101_3200 : proved 3101 3200 refit40_17 := by
  change skewCheck 3101 3200 271 2 ⟨70,96,28,28,11,19,172⟩ = true
  exact skewCheck_of_vals refit40_17_stats refit40_17_rank refit40_17_u refit40_17_v (by decide +kernel)

def refit40_18 : Device := ⟨⟨158,216,65,65,26,91,592⟩, 499, 4⟩
private theorem refit40_18_stats : triStatsFast 216 65 65 26 = (199260, 24653340, 8252478) := by decide +kernel
private theorem refit40_18_rank_0 : triRankChunk 158 65 65 26 70 147 0 = 452214 := by decide +kernel
private theorem refit40_18_rank_1 : triRankChunk 158 65 65 26 70 77 452214 = 4092288 := by decide +kernel
private theorem refit40_18_rank_2 : triRankChunk 158 65 65 26 70 7 4092288 = 9170334 := by decide +kernel
private theorem refit40_18_rank_3 : triRankChunk 158 65 65 26 7 0 9170334 = 9183228 := by decide +kernel
private theorem refit40_18_rank : triRankFastB 158 216 65 65 26 = 9183228 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 70 + 147 by decide, triRankChunk_add, Nat.zero_add, refit40_18_rank_0]
  rw [show 147 = 70 + 77 by decide, triRankChunk_add, Nat.zero_add, refit40_18_rank_1]
  rw [show 77 = 70 + 7 by decide, triRankChunk_add, Nat.zero_add, refit40_18_rank_2]
  exact refit40_18_rank_3
private def cML_refit40_18_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 675, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_refit40_18_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_refit40_18_v : cFastB 65 65 26 281 65 65 = 1080 := by decide +kernel
private theorem root_refit40_18_v : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem cm_refit40_18_v : buildCMid 65 65 26 281 (nmin (216 + 1) 65) 0 = cML_refit40_18_v := by decide +kernel
private theorem rl_refit40_18_v : buildRInf 91 1080 200 1 = rIL_refit40_18_v := by decide +kernel
private theorem refit40_18_v_0 : pluckerChunk 216 65 65 26 281 91 32 cML_refit40_18_v rIL_refit40_18_v 1080 26 320 0 0 = (196882, 18475092) := by decide +kernel
private theorem refit40_18_v_1 : pluckerChunk 216 65 65 26 281 91 32 cML_refit40_18_v rIL_refit40_18_v 1080 26 294 196882 18475092 = (1300374, 124937961) := by decide +kernel
private theorem refit40_18_v_2 : pluckerChunk 216 65 65 26 281 91 32 cML_refit40_18_v rIL_refit40_18_v 1080 26 268 1300374 124937961 = (3441960, 344822764) := by decide +kernel
private theorem refit40_18_v_3 : pluckerChunk 216 65 65 26 281 91 32 cML_refit40_18_v rIL_refit40_18_v 1080 26 242 3441960 344822764 = (5106844, 553297810) := by decide +kernel
private theorem refit40_18_v_4 : pluckerChunk 216 65 65 26 281 91 32 cML_refit40_18_v rIL_refit40_18_v 1080 26 216 5106844 553297810 = (6041687, 694668350) := by decide +kernel
private theorem refit40_18_v_5 : pluckerChunk 216 65 65 26 281 91 32 cML_refit40_18_v rIL_refit40_18_v 1080 26 190 6041687 694668350 = (6304092, 741105698) := by decide +kernel
private theorem refit40_18_v_6 : pluckerChunk 216 65 65 26 281 91 32 cML_refit40_18_v rIL_refit40_18_v 1080 26 164 6304092 741105698 = (6307071, 741713655) := by decide +kernel
private theorem refit40_18_v_7 : pluckerChunk 216 65 65 26 281 91 32 cML_refit40_18_v rIL_refit40_18_v 1080 26 138 6307071 741713655 = (6307071, 741713655) := by decide +kernel
private theorem refit40_18_v_8 : pluckerChunk 216 65 65 26 281 91 32 cML_refit40_18_v rIL_refit40_18_v 1080 26 112 6307071 741713655 = (6307071, 741713655) := by decide +kernel
private theorem refit40_18_v_9 : pluckerChunk 216 65 65 26 281 91 32 cML_refit40_18_v rIL_refit40_18_v 1080 26 86 6307071 741713655 = (6307071, 741713655) := by decide +kernel
private theorem refit40_18_v_10 : pluckerChunk 216 65 65 26 281 91 32 cML_refit40_18_v rIL_refit40_18_v 1080 26 60 6307071 741713655 = (6307071, 741713655) := by decide +kernel
private theorem refit40_18_v_11 : pluckerChunk 216 65 65 26 281 91 32 cML_refit40_18_v rIL_refit40_18_v 1080 26 34 6307071 741713655 = (6307071, 741713655) := by decide +kernel
private theorem refit40_18_v_12 : pluckerChunk 216 65 65 26 281 91 32 cML_refit40_18_v rIL_refit40_18_v 1080 26 8 6307071 741713655 = (6307071, 741713655) := by decide +kernel
private theorem refit40_18_v_13 : pluckerChunk 216 65 65 26 281 91 32 cML_refit40_18_v rIL_refit40_18_v 1080 8 0 6307071 741713655 = (6307071, 741713655) := by decide +kernel
private theorem refit40_18_v : pluckerUGFast 216 65 65 26 281 91 = (6307071, 741713655) := by
  apply pluckerUGFast_of_chunk cMF_refit40_18_v root_refit40_18_v cm_refit40_18_v rl_refit40_18_v
  rw [show 65 + 281 = 26 + 320 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_v_0]
  rw [show 320 = 26 + 294 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_v_1]
  rw [show 294 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_v_2]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_v_3]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_v_4]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_v_5]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_v_6]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_v_7]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_v_8]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_v_9]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_v_10]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_v_11]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_v_12]
  exact refit40_18_v_13
private def cML_refit40_18_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 675, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_refit40_18_u : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059]
private theorem cMF_refit40_18_u : cFastB 65 65 26 281 65 65 = 1080 := by decide +kernel
private theorem root_refit40_18_u : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem cm_refit40_18_u : buildCMid 65 65 26 281 (nmin (216 + 1) 65) 0 = cML_refit40_18_u := by decide +kernel
private theorem rl_refit40_18_u : buildRInf 4 1080 200 1 = rIL_refit40_18_u := by decide +kernel
private theorem refit40_18_u_0 : pluckerChunk 216 65 65 26 281 4 32 cML_refit40_18_u rIL_refit40_18_u 1080 26 320 0 0 = (347305, 2371305) := by decide +kernel
private theorem refit40_18_u_1 : pluckerChunk 216 65 65 26 281 4 32 cML_refit40_18_u rIL_refit40_18_u 1080 26 294 347305 2371305 = (2409885, 21757353) := by decide +kernel
private theorem refit40_18_u_2 : pluckerChunk 216 65 65 26 281 4 32 cML_refit40_18_u rIL_refit40_18_u 1080 26 268 2409885 21757353 = (6823902, 83154587) := by decide +kernel
private theorem refit40_18_u_3 : pluckerChunk 216 65 65 26 281 4 32 cML_refit40_18_u rIL_refit40_18_u 1080 26 242 6823902 83154587 = (11182346, 210163863) := by decide +kernel
private theorem refit40_18_u_4 : pluckerChunk 216 65 65 26 281 4 32 cML_refit40_18_u rIL_refit40_18_u 1080 26 216 11182346 210163863 = (14872173, 404264368) := by decide +kernel
private theorem refit40_18_u_5 : pluckerChunk 216 65 65 26 281 4 32 cML_refit40_18_u rIL_refit40_18_u 1080 26 190 14872173 404264368 = (17833391, 636459968) := by decide +kernel
private theorem refit40_18_u_6 : pluckerChunk 216 65 65 26 281 4 32 cML_refit40_18_u rIL_refit40_18_u 1080 26 164 17833391 636459968 = (20064529, 868957064) := by decide +kernel
private theorem refit40_18_u_7 : pluckerChunk 216 65 65 26 281 4 32 cML_refit40_18_u rIL_refit40_18_u 1080 26 138 20064529 868957064 = (21565587, 1063791496) := by decide +kernel
private theorem refit40_18_u_8 : pluckerChunk 216 65 65 26 281 4 32 cML_refit40_18_u rIL_refit40_18_u 1080 26 112 21565587 1063791496 = (22347330, 1184808591) := by decide +kernel
private theorem refit40_18_u_9 : pluckerChunk 216 65 65 26 281 4 32 cML_refit40_18_u rIL_refit40_18_u 1080 26 86 22347330 1184808591 = (22560244, 1222917973) := by decide +kernel
private theorem refit40_18_u_10 : pluckerChunk 216 65 65 26 281 4 32 cML_refit40_18_u rIL_refit40_18_u 1080 26 60 22560244 1222917973 = (22565019, 1223886526) := by decide +kernel
private theorem refit40_18_u_11 : pluckerChunk 216 65 65 26 281 4 32 cML_refit40_18_u rIL_refit40_18_u 1080 26 34 22565019 1223886526 = (22565019, 1223886526) := by decide +kernel
private theorem refit40_18_u_12 : pluckerChunk 216 65 65 26 281 4 32 cML_refit40_18_u rIL_refit40_18_u 1080 26 8 22565019 1223886526 = (22565019, 1223886526) := by decide +kernel
private theorem refit40_18_u_13 : pluckerChunk 216 65 65 26 281 4 32 cML_refit40_18_u rIL_refit40_18_u 1080 8 0 22565019 1223886526 = (22565019, 1223886526) := by decide +kernel
private theorem refit40_18_u : pluckerUGFast 216 65 65 26 281 4 = (22565019, 1223886526) := by
  apply pluckerUGFast_of_chunk cMF_refit40_18_u root_refit40_18_u cm_refit40_18_u rl_refit40_18_u
  rw [show 65 + 281 = 26 + 320 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_u_0]
  rw [show 320 = 26 + 294 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_u_1]
  rw [show 294 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_u_2]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_u_3]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_u_4]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_u_5]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_u_6]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_u_7]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_u_8]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_u_9]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_u_10]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_u_11]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, refit40_18_u_12]
  exact refit40_18_u_13
theorem refit40_18_checked3101_3200 : proved 3101 3200 refit40_18 := by
  change skewCheck 3101 3200 499 4 ⟨158,216,65,65,26,91,592⟩ = true
  exact skewCheck_of_vals refit40_18_stats refit40_18_rank refit40_18_u refit40_18_v (by decide +kernel)

def refit40_19 : Device := ⟨⟨169,231,70,70,29,70,205⟩, 599, 5⟩
private theorem refit40_19_stats : triStatsFast 231 70 70 29 = (248220, 32873505, 11121865) := by decide +kernel
private theorem refit40_19_rank_0 : triRankChunk 169 70 70 29 70 162 0 = 490278 := by decide +kernel
private theorem refit40_19_rank_1 : triRankChunk 169 70 70 29 70 92 490278 = 4464060 := by decide +kernel
private theorem refit40_19_rank_2 : triRankChunk 169 70 70 29 70 22 4464060 = 11906557 := by decide +kernel
private theorem refit40_19_rank_3 : triRankChunk 169 70 70 29 22 0 11906557 = 12216735 := by decide +kernel
private theorem refit40_19_rank : triRankFastB 169 231 70 70 29 = 12216735 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 70 + 162 by decide, triRankChunk_add, Nat.zero_add, refit40_19_rank_0]
  rw [show 162 = 70 + 92 by decide, triRankChunk_add, Nat.zero_add, refit40_19_rank_1]
  rw [show 92 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, refit40_19_rank_2]
  exact refit40_19_rank_3
private def cML_refit40_19_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 825, 854, 882, 909, 935, 960, 984, 1007, 1029, 1050, 1070, 1089, 1107, 1124, 1140, 1155, 1169, 1182, 1194, 1205, 1215, 1224, 1232, 1239, 1245, 1250, 1254, 1257, 1259]
private def rIL_refit40_19_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200]
private theorem cMF_refit40_19_v : cFastB 70 70 29 301 70 70 = 1260 := by decide +kernel
private theorem root_refit40_19_v : Nat.sqrt 1260 = 35 := by decide +kernel
private theorem cm_refit40_19_v : buildCMid 70 70 29 301 (nmin (231 + 1) 70) 0 = cML_refit40_19_v := by decide +kernel
private theorem rl_refit40_19_v : buildRInf 70 1260 200 1 = rIL_refit40_19_v := by decide +kernel
private theorem refit40_19_v_0 : pluckerChunk 231 70 70 29 301 70 35 cML_refit40_19_v rIL_refit40_19_v 1260 26 345 0 0 = (259126, 18872790) := by decide +kernel
private theorem refit40_19_v_1 : pluckerChunk 231 70 70 29 301 70 35 cML_refit40_19_v rIL_refit40_19_v 1260 26 319 259126 18872790 = (1759482, 132049275) := by decide +kernel
private theorem refit40_19_v_2 : pluckerChunk 231 70 70 29 301 70 35 cML_refit40_19_v rIL_refit40_19_v 1260 26 293 1759482 132049275 = (5085698, 397419198) := by decide +kernel
private theorem refit40_19_v_3 : pluckerChunk 231 70 70 29 301 70 35 cML_refit40_19_v rIL_refit40_19_v 1260 26 267 5085698 397419198 = (8273820, 715478036) := by decide +kernel
private theorem refit40_19_v_4 : pluckerChunk 231 70 70 29 301 70 35 cML_refit40_19_v rIL_refit40_19_v 1260 26 241 8273820 715478036 = (10610180, 1009376706) := by decide +kernel
private theorem refit40_19_v_5 : pluckerChunk 231 70 70 29 301 70 35 cML_refit40_19_v rIL_refit40_19_v 1260 26 215 10610180 1009376706 = (12094780, 1234823610) := by decide +kernel
private theorem refit40_19_v_6 : pluckerChunk 231 70 70 29 301 70 35 cML_refit40_19_v rIL_refit40_19_v 1260 26 189 12094780 1234823610 = (12739775, 1349639286) := by decide +kernel
private theorem refit40_19_v_7 : pluckerChunk 231 70 70 29 301 70 35 cML_refit40_19_v rIL_refit40_19_v 1260 26 163 12739775 1349639286 = (12811430, 1364215881) := by decide +kernel
private theorem refit40_19_v_8 : pluckerChunk 231 70 70 29 301 70 35 cML_refit40_19_v rIL_refit40_19_v 1260 26 137 12811430 1364215881 = (12811430, 1364215881) := by decide +kernel
private theorem refit40_19_v_9 : pluckerChunk 231 70 70 29 301 70 35 cML_refit40_19_v rIL_refit40_19_v 1260 26 111 12811430 1364215881 = (12811430, 1364215881) := by decide +kernel
private theorem refit40_19_v_10 : pluckerChunk 231 70 70 29 301 70 35 cML_refit40_19_v rIL_refit40_19_v 1260 26 85 12811430 1364215881 = (12811430, 1364215881) := by decide +kernel
private theorem refit40_19_v_11 : pluckerChunk 231 70 70 29 301 70 35 cML_refit40_19_v rIL_refit40_19_v 1260 26 59 12811430 1364215881 = (12811430, 1364215881) := by decide +kernel
private theorem refit40_19_v_12 : pluckerChunk 231 70 70 29 301 70 35 cML_refit40_19_v rIL_refit40_19_v 1260 26 33 12811430 1364215881 = (12811430, 1364215881) := by decide +kernel
private theorem refit40_19_v_13 : pluckerChunk 231 70 70 29 301 70 35 cML_refit40_19_v rIL_refit40_19_v 1260 26 7 12811430 1364215881 = (12811430, 1364215881) := by decide +kernel
private theorem refit40_19_v_14 : pluckerChunk 231 70 70 29 301 70 35 cML_refit40_19_v rIL_refit40_19_v 1260 7 0 12811430 1364215881 = (12811430, 1364215881) := by decide +kernel
private theorem refit40_19_v : pluckerUGFast 231 70 70 29 301 70 = (12811430, 1364215881) := by
  apply pluckerUGFast_of_chunk cMF_refit40_19_v root_refit40_19_v cm_refit40_19_v rl_refit40_19_v
  rw [show 70 + 301 = 26 + 345 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_v_0]
  rw [show 345 = 26 + 319 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_v_1]
  rw [show 319 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_v_2]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_v_3]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_v_4]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_v_5]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_v_6]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_v_7]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_v_8]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_v_9]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_v_10]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_v_11]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_v_12]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_v_13]
  exact refit40_19_v_14
private def cML_refit40_19_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 825, 854, 882, 909, 935, 960, 984, 1007, 1029, 1050, 1070, 1089, 1107, 1124, 1140, 1155, 1169, 1182, 1194, 1205, 1215, 1224, 1232, 1239, 1245, 1250, 1254, 1257, 1259]
private def rIL_refit40_19_u : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251]
private theorem cMF_refit40_19_u : cFastB 70 70 29 301 70 70 = 1260 := by decide +kernel
private theorem root_refit40_19_u : Nat.sqrt 1260 = 35 := by decide +kernel
private theorem cm_refit40_19_u : buildCMid 70 70 29 301 (nmin (231 + 1) 70) 0 = cML_refit40_19_u := by decide +kernel
private theorem rl_refit40_19_u : buildRInf 5 1260 200 1 = rIL_refit40_19_u := by decide +kernel
private theorem refit40_19_u_0 : pluckerChunk 231 70 70 29 301 5 35 cML_refit40_19_u rIL_refit40_19_u 1260 26 345 0 0 = (371511, 2907750) := by decide +kernel
private theorem refit40_19_u_1 : pluckerChunk 231 70 70 29 301 5 35 cML_refit40_19_u rIL_refit40_19_u 1260 26 319 371511 2907750 = (2588427, 25947240) := by decide +kernel
private theorem refit40_19_u_2 : pluckerChunk 231 70 70 29 301 5 35 cML_refit40_19_u rIL_refit40_19_u 1260 26 293 2588427 25947240 = (7731430, 97899768) := by decide +kernel
private theorem refit40_19_u_3 : pluckerChunk 231 70 70 29 301 5 35 cML_refit40_19_u rIL_refit40_19_u 1260 26 267 7731430 97899768 = (13300335, 248154237) := by decide +kernel
private theorem refit40_19_u_4 : pluckerChunk 231 70 70 29 301 5 35 cML_refit40_19_u rIL_refit40_19_u 1260 26 241 13300335 248154237 = (18127516, 485861314) := by decide +kernel
private theorem refit40_19_u_5 : pluckerChunk 231 70 70 29 301 5 35 cML_refit40_19_u rIL_refit40_19_u 1260 26 215 18127516 485861314 = (22110040, 784076218) := by decide +kernel
private theorem refit40_19_u_6 : pluckerChunk 231 70 70 29 301 5 35 cML_refit40_19_u rIL_refit40_19_u 1260 26 189 22110040 784076218 = (25240804, 1099439890) := by decide +kernel
private theorem refit40_19_u_7 : pluckerChunk 231 70 70 29 301 5 35 cML_refit40_19_u rIL_refit40_19_u 1260 26 163 25240804 1099439890 = (27519808, 1387660810) := by decide +kernel
private theorem refit40_19_u_8 : pluckerChunk 231 70 70 29 301 5 35 cML_refit40_19_u rIL_refit40_19_u 1260 26 137 27519808 1387660810 = (28947307, 1604489767) := by decide +kernel
private theorem refit40_19_u_9 : pluckerChunk 231 70 70 29 301 5 35 cML_refit40_19_u rIL_refit40_19_u 1260 26 111 28947307 1604489767 = (29578652, 1716044979) := by decide +kernel
private theorem refit40_19_u_10 : pluckerChunk 231 70 70 29 301 5 35 cML_refit40_19_u rIL_refit40_19_u 1260 26 85 29578652 1716044979 = (29688970, 1738168726) := by decide +kernel
private theorem refit40_19_u_11 : pluckerChunk 231 70 70 29 301 5 35 cML_refit40_19_u rIL_refit40_19_u 1260 26 59 29688970 1738168726 = (29688979, 1738170792) := by decide +kernel
private theorem refit40_19_u_12 : pluckerChunk 231 70 70 29 301 5 35 cML_refit40_19_u rIL_refit40_19_u 1260 26 33 29688979 1738170792 = (29688979, 1738170792) := by decide +kernel
private theorem refit40_19_u_13 : pluckerChunk 231 70 70 29 301 5 35 cML_refit40_19_u rIL_refit40_19_u 1260 26 7 29688979 1738170792 = (29688979, 1738170792) := by decide +kernel
private theorem refit40_19_u_14 : pluckerChunk 231 70 70 29 301 5 35 cML_refit40_19_u rIL_refit40_19_u 1260 7 0 29688979 1738170792 = (29688979, 1738170792) := by decide +kernel
private theorem refit40_19_u : pluckerUGFast 231 70 70 29 301 5 = (29688979, 1738170792) := by
  apply pluckerUGFast_of_chunk cMF_refit40_19_u root_refit40_19_u cm_refit40_19_u rl_refit40_19_u
  rw [show 70 + 301 = 26 + 345 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_u_0]
  rw [show 345 = 26 + 319 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_u_1]
  rw [show 319 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_u_2]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_u_3]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_u_4]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_u_5]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_u_6]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_u_7]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_u_8]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_u_9]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_u_10]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_u_11]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_u_12]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, refit40_19_u_13]
  exact refit40_19_u_14
theorem refit40_19_checked3101_3200 : proved 3101 3200 refit40_19 := by
  change skewCheck 3101 3200 599 5 ⟨169,231,70,70,29,70,205⟩ = true
  exact skewCheck_of_vals refit40_19_stats refit40_19_rank refit40_19_u refit40_19_v (by decide +kernel)

def refit40_20 : Device := ⟨⟨114,156,47,47,20,23,95⟩, 302, 2⟩
private theorem refit40_20_stats : triStatsFast 156 47 47 20 = (78498, 7015232, 2364166) := by decide +kernel
private theorem refit40_20_rank_0 : triRankChunk 114 47 47 20 70 87 0 = 366121 := by decide +kernel
private theorem refit40_20_rank_1 : triRankChunk 114 47 47 20 70 17 366121 = 2512449 := by decide +kernel
private theorem refit40_20_rank_2 : triRankChunk 114 47 47 20 17 0 2512449 = 2611287 := by decide +kernel
private theorem refit40_20_rank : triRankFastB 114 156 47 47 20 = 2611287 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 70 + 87 by decide, triRankChunk_add, Nat.zero_add, refit40_20_rank_0]
  rw [show 87 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, refit40_20_rank_1]
  exact refit40_20_rank_2
private def cML_refit40_20_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_refit40_20_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578]
private theorem cMF_refit40_20_v : cFastB 47 47 20 203 47 47 = 588 := by decide +kernel
private theorem root_refit40_20_v : Nat.sqrt 588 = 24 := by decide +kernel
private theorem cm_refit40_20_v : buildCMid 47 47 20 203 (nmin (156 + 1) 47) 0 = cML_refit40_20_v := by decide +kernel
private theorem rl_refit40_20_v : buildRInf 23 588 200 1 = rIL_refit40_20_v := by decide +kernel
private theorem refit40_20_v_0 : pluckerChunk 156 47 47 20 203 23 24 cML_refit40_20_v rIL_refit40_20_v 588 26 224 0 0 = (210714, 5444172) := by decide +kernel
private theorem refit40_20_v_1 : pluckerChunk 156 47 47 20 203 23 24 cML_refit40_20_v rIL_refit40_20_v 588 26 198 210714 5444172 = (1364436, 38898937) := by decide +kernel
private theorem refit40_20_v_2 : pluckerChunk 156 47 47 20 203 23 24 cML_refit40_20_v rIL_refit40_20_v 588 26 172 1364436 38898937 = (2689738, 100517317) := by decide +kernel
private theorem refit40_20_v_3 : pluckerChunk 156 47 47 20 203 23 24 cML_refit40_20_v rIL_refit40_20_v 588 26 146 2689738 100517317 = (3617548, 167652151) := by decide +kernel
private theorem refit40_20_v_4 : pluckerChunk 156 47 47 20 203 23 24 cML_refit40_20_v rIL_refit40_20_v 588 26 120 3617548 167652151 = (4147870, 219633768) := by decide +kernel
private theorem refit40_20_v_5 : pluckerChunk 156 47 47 20 203 23 24 cML_refit40_20_v rIL_refit40_20_v 588 26 94 4147870 219633768 = (4298194, 238026270) := by decide +kernel
private theorem refit40_20_v_6 : pluckerChunk 156 47 47 20 203 23 24 cML_refit40_20_v rIL_refit40_20_v 588 26 68 4298194 238026270 = (4299080, 238157169) := by decide +kernel
private theorem refit40_20_v_7 : pluckerChunk 156 47 47 20 203 23 24 cML_refit40_20_v rIL_refit40_20_v 588 26 42 4299080 238157169 = (4299080, 238157169) := by decide +kernel
private theorem refit40_20_v_8 : pluckerChunk 156 47 47 20 203 23 24 cML_refit40_20_v rIL_refit40_20_v 588 26 16 4299080 238157169 = (4299080, 238157169) := by decide +kernel
private theorem refit40_20_v_9 : pluckerChunk 156 47 47 20 203 23 24 cML_refit40_20_v rIL_refit40_20_v 588 16 0 4299080 238157169 = (4299080, 238157169) := by decide +kernel
private theorem refit40_20_v : pluckerUGFast 156 47 47 20 203 23 = (4299080, 238157169) := by
  apply pluckerUGFast_of_chunk cMF_refit40_20_v root_refit40_20_v cm_refit40_20_v rl_refit40_20_v
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, refit40_20_v_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, refit40_20_v_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, refit40_20_v_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, refit40_20_v_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, refit40_20_v_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, refit40_20_v_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, refit40_20_v_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, refit40_20_v_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, refit40_20_v_8]
  exact refit40_20_v_9
private def cML_refit40_20_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_refit40_20_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567]
private theorem cMF_refit40_20_u : cFastB 47 47 20 203 47 47 = 588 := by decide +kernel
private theorem root_refit40_20_u : Nat.sqrt 588 = 24 := by decide +kernel
private theorem cm_refit40_20_u : buildCMid 47 47 20 203 (nmin (156 + 1) 47) 0 = cML_refit40_20_u := by decide +kernel
private theorem rl_refit40_20_u : buildRInf 2 588 200 1 = rIL_refit40_20_u := by decide +kernel
private theorem refit40_20_u_0 : pluckerChunk 156 47 47 20 203 2 24 cML_refit40_20_u rIL_refit40_20_u 588 26 224 0 0 = (247023, 1193961) := by decide +kernel
private theorem refit40_20_u_1 : pluckerChunk 156 47 47 20 203 2 24 cML_refit40_20_u rIL_refit40_20_u 588 26 198 247023 1193961 = (1628846, 11769507) := by decide +kernel
private theorem refit40_20_u_2 : pluckerChunk 156 47 47 20 203 2 24 cML_refit40_20_u rIL_refit40_20_u 588 26 172 1628846 11769507 = (3378619, 44720976) := by decide +kernel
private theorem refit40_20_u_3 : pluckerChunk 156 47 47 20 203 2 24 cML_refit40_20_u rIL_refit40_20_u 588 26 146 3378619 44720976 = (4769766, 102850460) := by decide +kernel
private theorem refit40_20_u_4 : pluckerChunk 156 47 47 20 203 2 24 cML_refit40_20_u rIL_refit40_20_u 588 26 120 4769766 102850460 = (5763824, 169907944) := by decide +kernel
private theorem refit40_20_u_5 : pluckerChunk 156 47 47 20 203 2 24 cML_refit40_20_u rIL_refit40_20_u 588 26 94 5763824 169907944 = (6360395, 225257215) := by decide +kernel
private theorem refit40_20_u_6 : pluckerChunk 156 47 47 20 203 2 24 cML_refit40_20_u rIL_refit40_20_u 588 26 68 6360395 225257215 = (6580342, 250937954) := by decide +kernel
private theorem refit40_20_u_7 : pluckerChunk 156 47 47 20 203 2 24 cML_refit40_20_u rIL_refit40_20_u 588 26 42 6580342 250937954 = (6595266, 253001338) := by decide +kernel
private theorem refit40_20_u_8 : pluckerChunk 156 47 47 20 203 2 24 cML_refit40_20_u rIL_refit40_20_u 588 26 16 6595266 253001338 = (6595266, 253001338) := by decide +kernel
private theorem refit40_20_u_9 : pluckerChunk 156 47 47 20 203 2 24 cML_refit40_20_u rIL_refit40_20_u 588 16 0 6595266 253001338 = (6595266, 253001338) := by decide +kernel
private theorem refit40_20_u : pluckerUGFast 156 47 47 20 203 2 = (6595266, 253001338) := by
  apply pluckerUGFast_of_chunk cMF_refit40_20_u root_refit40_20_u cm_refit40_20_u rl_refit40_20_u
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, refit40_20_u_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, refit40_20_u_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, refit40_20_u_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, refit40_20_u_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, refit40_20_u_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, refit40_20_u_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, refit40_20_u_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, refit40_20_u_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, refit40_20_u_8]
  exact refit40_20_u_9
theorem refit40_20_checked3101_3200 : proved 3101 3200 refit40_20 := by
  change skewCheck 3101 3200 302 2 ⟨114,156,47,47,20,23,95⟩ = true
  exact skewCheck_of_vals refit40_20_stats refit40_20_rank refit40_20_u refit40_20_v (by decide +kernel)

def refit40_21 : Device := ⟨⟨64,88,26,26,10,10,87⟩, 302, 2⟩
private theorem refit40_21_stats : triStatsFast 88 26 26 10 = (14212, 714527, 232738) := by decide +kernel
private theorem refit40_21_rank_0 : triRankChunk 64 26 26 10 70 19 0 = 205136 := by decide +kernel
private theorem refit40_21_rank_1 : triRankChunk 64 26 26 10 19 0 205136 = 266386 := by decide +kernel
private theorem refit40_21_rank : triRankFastB 64 88 26 26 10 = 266386 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, refit40_21_rank_0]
  exact refit40_21_rank_1
private def cML_refit40_21_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_refit40_21_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177]
private theorem cMF_refit40_21_v : cFastB 26 26 10 114 26 26 = 187 := by decide +kernel
private theorem root_refit40_21_v : Nat.sqrt 187 = 13 := by decide +kernel
private theorem cm_refit40_21_v : buildCMid 26 26 10 114 (nmin (88 + 1) 26) 0 = cML_refit40_21_v := by decide +kernel
private theorem rl_refit40_21_v : buildRInf 10 187 200 1 = rIL_refit40_21_v := by decide +kernel
private theorem refit40_21_v_0 : pluckerChunk 88 26 26 10 114 10 13 cML_refit40_21_v rIL_refit40_21_v 187 26 114 0 0 = (114711, 1479670) := by decide +kernel
private theorem refit40_21_v_1 : pluckerChunk 88 26 26 10 114 10 13 cML_refit40_21_v rIL_refit40_21_v 187 26 88 114711 1479670 = (356195, 7611219) := by decide +kernel
private theorem refit40_21_v_2 : pluckerChunk 88 26 26 10 114 10 13 cML_refit40_21_v rIL_refit40_21_v 187 26 62 356195 7611219 = (471310, 13405955) := by decide +kernel
private theorem refit40_21_v_3 : pluckerChunk 88 26 26 10 114 10 13 cML_refit40_21_v rIL_refit40_21_v 187 26 36 471310 13405955 = (483379, 14264245) := by decide +kernel
private theorem refit40_21_v_4 : pluckerChunk 88 26 26 10 114 10 13 cML_refit40_21_v rIL_refit40_21_v 187 26 10 483379 14264245 = (483379, 14264245) := by decide +kernel
private theorem refit40_21_v_5 : pluckerChunk 88 26 26 10 114 10 13 cML_refit40_21_v rIL_refit40_21_v 187 10 0 483379 14264245 = (483379, 14264245) := by decide +kernel
private theorem refit40_21_v : pluckerUGFast 88 26 26 10 114 10 = (483379, 14264245) := by
  apply pluckerUGFast_of_chunk cMF_refit40_21_v root_refit40_21_v cm_refit40_21_v rl_refit40_21_v
  rw [show 26 + 114 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, refit40_21_v_0]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, refit40_21_v_1]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, refit40_21_v_2]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, refit40_21_v_3]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, refit40_21_v_4]
  exact refit40_21_v_5
private def cML_refit40_21_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_refit40_21_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem cMF_refit40_21_u : cFastB 26 26 10 114 26 26 = 187 := by decide +kernel
private theorem root_refit40_21_u : Nat.sqrt 187 = 13 := by decide +kernel
private theorem cm_refit40_21_u : buildCMid 26 26 10 114 (nmin (88 + 1) 26) 0 = cML_refit40_21_u := by decide +kernel
private theorem rl_refit40_21_u : buildRInf 2 187 200 1 = rIL_refit40_21_u := by decide +kernel
private theorem refit40_21_u_0 : pluckerChunk 88 26 26 10 114 2 13 cML_refit40_21_u rIL_refit40_21_u 187 26 114 0 0 = (128451, 627802) := by decide +kernel
private theorem refit40_21_u_1 : pluckerChunk 88 26 26 10 114 2 13 cML_refit40_21_u rIL_refit40_21_u 187 26 88 128451 627802 = (422536, 4997733) := by decide +kernel
private theorem refit40_21_u_2 : pluckerChunk 88 26 26 10 114 2 13 cML_refit40_21_u rIL_refit40_21_u 187 26 62 422536 4997733 = (594539, 11709516) := by decide +kernel
private theorem refit40_21_u_3 : pluckerChunk 88 26 26 10 114 2 13 cML_refit40_21_u rIL_refit40_21_u 187 26 36 594539 11709516 = (644311, 14790433) := by decide +kernel
private theorem refit40_21_u_4 : pluckerChunk 88 26 26 10 114 2 13 cML_refit40_21_u rIL_refit40_21_u 187 26 10 644311 14790433 = (644580, 14812644) := by decide +kernel
private theorem refit40_21_u_5 : pluckerChunk 88 26 26 10 114 2 13 cML_refit40_21_u rIL_refit40_21_u 187 10 0 644580 14812644 = (644580, 14812644) := by decide +kernel
private theorem refit40_21_u : pluckerUGFast 88 26 26 10 114 2 = (644580, 14812644) := by
  apply pluckerUGFast_of_chunk cMF_refit40_21_u root_refit40_21_u cm_refit40_21_u rl_refit40_21_u
  rw [show 26 + 114 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, refit40_21_u_0]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, refit40_21_u_1]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, refit40_21_u_2]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, refit40_21_u_3]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, refit40_21_u_4]
  exact refit40_21_u_5
theorem refit40_21_checked3101_3200 : proved 3101 3200 refit40_21 := by
  change skewCheck 3101 3200 302 2 ⟨64,88,26,26,10,10,87⟩ = true
  exact skewCheck_of_vals refit40_21_stats refit40_21_rank refit40_21_u refit40_21_v (by decide +kernel)


end Koala7039.Projection.Cases
