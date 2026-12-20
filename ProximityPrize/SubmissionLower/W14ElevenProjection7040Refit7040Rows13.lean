import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows12
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refit40_85 : Device := ⟨⟨36,49,14,14,5,1,135⟩, 60, 0⟩
private theorem refit40_85_stats : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem refit40_85_rank_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem refit40_85_rank : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact refit40_85_rank_0
private def cML_refit40_85_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_refit40_85_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem cMF_refit40_85_v : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_refit40_85_v : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_refit40_85_v : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_refit40_85_v := by decide +kernel
private theorem rl_refit40_85_v : buildRInf 1 60 200 1 = rIL_refit40_85_v := by decide +kernel
private theorem refit40_85_v_0 : pluckerChunk 49 14 14 5 63 1 7 cML_refit40_85_v rIL_refit40_85_v 60 26 51 0 0 = (38402, 225891) := by decide +kernel
private theorem refit40_85_v_1 : pluckerChunk 49 14 14 5 63 1 7 cML_refit40_85_v rIL_refit40_85_v 60 26 25 38402 225891 = (64963, 828344) := by decide +kernel
private theorem refit40_85_v_2 : pluckerChunk 49 14 14 5 63 1 7 cML_refit40_85_v rIL_refit40_85_v 60 25 0 64963 828344 = (65757, 861247) := by decide +kernel
private theorem refit40_85_v : pluckerUGFast 49 14 14 5 63 1 = (65757, 861247) := by
  apply pluckerUGFast_of_chunk cMF_refit40_85_v root_refit40_85_v cm_refit40_85_v rl_refit40_85_v
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, refit40_85_v_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, refit40_85_v_1]
  exact refit40_85_v_2
private def cML_refit40_85_u : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_refit40_85_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_refit40_85_u : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_refit40_85_u : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_refit40_85_u : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_refit40_85_u := by decide +kernel
private theorem rl_refit40_85_u : buildRInf 0 60 200 1 = rIL_refit40_85_u := by decide +kernel
private theorem refit40_85_u_0 : pluckerChunk 49 14 14 5 63 0 7 cML_refit40_85_u rIL_refit40_85_u 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem refit40_85_u_1 : pluckerChunk 49 14 14 5 63 0 7 cML_refit40_85_u rIL_refit40_85_u 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem refit40_85_u_2 : pluckerChunk 49 14 14 5 63 0 7 cML_refit40_85_u rIL_refit40_85_u 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem refit40_85_u : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_refit40_85_u root_refit40_85_u cm_refit40_85_u rl_refit40_85_u
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, refit40_85_u_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, refit40_85_u_1]
  exact refit40_85_u_2
theorem refit40_85_checked3101_3200 : proved 3101 3200 refit40_85 := by
  change skewCheck 3101 3200 60 0 ⟨36,49,14,14,5,1,135⟩ = true
  exact skewCheck_of_vals refit40_85_stats refit40_85_rank refit40_85_u refit40_85_v (by decide +kernel)

def refit40_86 : Device := ⟨⟨54,74,22,22,8,4,75⟩, 182, 2⟩
private theorem refit40_86_stats : triStatsFast 74 22 22 8 = (8640, 365490, 118500) := by decide +kernel
private theorem refit40_86_rank_0 : triRankChunk 54 22 22 8 70 5 0 = 135734 := by decide +kernel
private theorem refit40_86_rank_1 : triRankChunk 54 22 22 8 5 0 135734 = 137519 := by decide +kernel
private theorem refit40_86_rank : triRankFastB 54 74 22 22 8 = 137519 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, refit40_86_rank_0]
  exact refit40_86_rank_1
private def cML_refit40_86_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_refit40_86_v : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126]
private theorem cMF_refit40_86_v : cFastB 22 22 8 96 22 22 = 135 := by decide +kernel
private theorem root_refit40_86_v : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_refit40_86_v : buildCMid 22 22 8 96 (nmin (74 + 1) 22) 0 = cML_refit40_86_v := by decide +kernel
private theorem rl_refit40_86_v : buildRInf 4 135 200 1 = rIL_refit40_86_v := by decide +kernel
private theorem refit40_86_v_0 : pluckerChunk 74 22 22 8 96 4 11 cML_refit40_86_v rIL_refit40_86_v 135 26 92 0 0 = (94493, 686993) := by decide +kernel
private theorem refit40_86_v_1 : pluckerChunk 74 22 22 8 96 4 11 cML_refit40_86_v rIL_refit40_86_v 135 26 66 94493 686993 = (239262, 3801230) := by decide +kernel
private theorem refit40_86_v_2 : pluckerChunk 74 22 22 8 96 4 11 cML_refit40_86_v rIL_refit40_86_v 135 26 40 239262 3801230 = (293190, 6246025) := by decide +kernel
private theorem refit40_86_v_3 : pluckerChunk 74 22 22 8 96 4 11 cML_refit40_86_v rIL_refit40_86_v 135 26 14 293190 6246025 = (294476, 6329942) := by decide +kernel
private theorem refit40_86_v_4 : pluckerChunk 74 22 22 8 96 4 11 cML_refit40_86_v rIL_refit40_86_v 135 14 0 294476 6329942 = (294476, 6329942) := by decide +kernel
private theorem refit40_86_v : pluckerUGFast 74 22 22 8 96 4 = (294476, 6329942) := by
  apply pluckerUGFast_of_chunk cMF_refit40_86_v root_refit40_86_v cm_refit40_86_v rl_refit40_86_v
  rw [show 22 + 96 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, refit40_86_v_0]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, refit40_86_v_1]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refit40_86_v_2]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refit40_86_v_3]
  exact refit40_86_v_4
private def cML_refit40_86_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_refit40_86_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_refit40_86_u : cFastB 22 22 8 96 22 22 = 135 := by decide +kernel
private theorem root_refit40_86_u : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_refit40_86_u : buildCMid 22 22 8 96 (nmin (74 + 1) 22) 0 = cML_refit40_86_u := by decide +kernel
private theorem rl_refit40_86_u : buildRInf 2 135 200 1 = rIL_refit40_86_u := by decide +kernel
private theorem refit40_86_u_0 : pluckerChunk 74 22 22 8 96 2 11 cML_refit40_86_u rIL_refit40_86_u 135 26 92 0 0 = (97838, 508054) := by decide +kernel
private theorem refit40_86_u_1 : pluckerChunk 74 22 22 8 96 2 11 cML_refit40_86_u rIL_refit40_86_u 135 26 66 97838 508054 = (254386, 3366968) := by decide +kernel
private theorem refit40_86_u_2 : pluckerChunk 74 22 22 8 96 2 11 cML_refit40_86_u rIL_refit40_86_u 135 26 40 254386 3366968 = (320463, 6159209) := by decide +kernel
private theorem refit40_86_u_3 : pluckerChunk 74 22 22 8 96 2 11 cML_refit40_86_u rIL_refit40_86_u 135 26 14 320463 6159209 = (324250, 6393766) := by decide +kernel
private theorem refit40_86_u_4 : pluckerChunk 74 22 22 8 96 2 11 cML_refit40_86_u rIL_refit40_86_u 135 14 0 324250 6393766 = (324250, 6393766) := by decide +kernel
private theorem refit40_86_u : pluckerUGFast 74 22 22 8 96 2 = (324250, 6393766) := by
  apply pluckerUGFast_of_chunk cMF_refit40_86_u root_refit40_86_u cm_refit40_86_u rl_refit40_86_u
  rw [show 22 + 96 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, refit40_86_u_0]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, refit40_86_u_1]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refit40_86_u_2]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refit40_86_u_3]
  exact refit40_86_u_4
theorem refit40_86_checked3101_3200 : proved 3101 3200 refit40_86 := by
  change skewCheck 3101 3200 182 2 ⟨54,74,22,22,8,4,75⟩ = true
  exact skewCheck_of_vals refit40_86_stats refit40_86_rank refit40_86_u refit40_86_v (by decide +kernel)

def refit40_87 : Device := ⟨⟨52,71,21,21,8,9,238⟩, 182, 2⟩
private theorem refit40_87_stats : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem refit40_87_rank_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem refit40_87_rank_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
private theorem refit40_87_rank : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, refit40_87_rank_0]
  exact refit40_87_rank_1
private def cML_refit40_87_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_refit40_87_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121]
private theorem cMF_refit40_87_v : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_refit40_87_v : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_refit40_87_v : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_refit40_87_v := by decide +kernel
private theorem rl_refit40_87_v : buildRInf 9 126 200 1 = rIL_refit40_87_v := by decide +kernel
private theorem refit40_87_v_0 : pluckerChunk 71 21 21 8 92 9 11 cML_refit40_87_v rIL_refit40_87_v 126 26 87 0 0 = (79624, 1000668) := by decide +kernel
private theorem refit40_87_v_1 : pluckerChunk 71 21 21 8 92 9 11 cML_refit40_87_v rIL_refit40_87_v 126 26 61 79624 1000668 = (183442, 3932077) := by decide +kernel
private theorem refit40_87_v_2 : pluckerChunk 71 21 21 8 92 9 11 cML_refit40_87_v rIL_refit40_87_v 126 26 35 183442 3932077 = (206060, 5063397) := by decide +kernel
private theorem refit40_87_v_3 : pluckerChunk 71 21 21 8 92 9 11 cML_refit40_87_v rIL_refit40_87_v 126 26 9 206060 5063397 = (206060, 5063397) := by decide +kernel
private theorem refit40_87_v_4 : pluckerChunk 71 21 21 8 92 9 11 cML_refit40_87_v rIL_refit40_87_v 126 9 0 206060 5063397 = (206060, 5063397) := by decide +kernel
private theorem refit40_87_v : pluckerUGFast 71 21 21 8 92 9 = (206060, 5063397) := by
  apply pluckerUGFast_of_chunk cMF_refit40_87_v root_refit40_87_v cm_refit40_87_v rl_refit40_87_v
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, refit40_87_v_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, refit40_87_v_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, refit40_87_v_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, refit40_87_v_3]
  exact refit40_87_v_4
private def cML_refit40_87_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_refit40_87_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_refit40_87_u : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_refit40_87_u : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_refit40_87_u : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_refit40_87_u := by decide +kernel
private theorem rl_refit40_87_u : buildRInf 2 126 200 1 = rIL_refit40_87_u := by decide +kernel
private theorem refit40_87_u_0 : pluckerChunk 71 21 21 8 92 2 11 cML_refit40_87_u rIL_refit40_87_u 126 26 87 0 0 = (91079, 482358) := by decide +kernel
private theorem refit40_87_u_1 : pluckerChunk 71 21 21 8 92 2 11 cML_refit40_87_u rIL_refit40_87_u 126 26 61 91079 482358 = (226043, 3049620) := by decide +kernel
private theorem refit40_87_u_2 : pluckerChunk 71 21 21 8 92 2 11 cML_refit40_87_u rIL_refit40_87_u 126 26 35 226043 3049620 = (276589, 5204221) := by decide +kernel
private theorem refit40_87_u_3 : pluckerChunk 71 21 21 8 92 2 11 cML_refit40_87_u rIL_refit40_87_u 126 26 9 276589 5204221 = (277964, 5289605) := by decide +kernel
private theorem refit40_87_u_4 : pluckerChunk 71 21 21 8 92 2 11 cML_refit40_87_u rIL_refit40_87_u 126 9 0 277964 5289605 = (277964, 5289605) := by decide +kernel
private theorem refit40_87_u : pluckerUGFast 71 21 21 8 92 2 = (277964, 5289605) := by
  apply pluckerUGFast_of_chunk cMF_refit40_87_u root_refit40_87_u cm_refit40_87_u rl_refit40_87_u
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, refit40_87_u_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, refit40_87_u_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, refit40_87_u_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, refit40_87_u_3]
  exact refit40_87_u_4
theorem refit40_87_checked3101_3200 : proved 3101 3200 refit40_87 := by
  change skewCheck 3101 3200 182 2 ⟨52,71,21,21,8,9,238⟩ = true
  exact skewCheck_of_vals refit40_87_stats refit40_87_rank refit40_87_u refit40_87_v (by decide +kernel)

def refit40_88 : Device := ⟨⟨59,81,23,23,8,8,130⟩, 182, 2⟩
private theorem refit40_88_stats : triStatsFast 81 23 23 8 = (10152, 467520, 144876) := by decide +kernel
private theorem refit40_88_rank_0 : triRankChunk 59 23 23 8 70 12 0 = 159312 := by decide +kernel
private theorem refit40_88_rank_1 : triRankChunk 59 23 23 8 12 0 159312 = 177300 := by decide +kernel
private theorem refit40_88_rank : triRankFastB 59 81 23 23 8 = 177300 := by
  apply triRankFastB_of_chunk
  rw [show 81 + 1 = 70 + 12 by decide, triRankChunk_add, Nat.zero_add, refit40_88_rank_0]
  exact refit40_88_rank_1
private def cML_refit40_88_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_refit40_88_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132]
private theorem cMF_refit40_88_v : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_refit40_88_v : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_refit40_88_v : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_refit40_88_v := by decide +kernel
private theorem rl_refit40_88_v : buildRInf 8 144 200 1 = rIL_refit40_88_v := by decide +kernel
private theorem refit40_88_v_0 : pluckerChunk 81 23 23 8 104 8 12 cML_refit40_88_v rIL_refit40_88_v 144 26 101 0 0 = (100814, 1130521) := by decide +kernel
private theorem refit40_88_v_1 : pluckerChunk 81 23 23 8 104 8 12 cML_refit40_88_v rIL_refit40_88_v 144 26 75 100814 1130521 = (263465, 5349560) := by decide +kernel
private theorem refit40_88_v_2 : pluckerChunk 81 23 23 8 104 8 12 cML_refit40_88_v rIL_refit40_88_v 144 26 49 263465 5349560 = (328816, 8635110) := by decide +kernel
private theorem refit40_88_v_3 : pluckerChunk 81 23 23 8 104 8 12 cML_refit40_88_v rIL_refit40_88_v 144 26 23 328816 8635110 = (331071, 8794292) := by decide +kernel
private theorem refit40_88_v_4 : pluckerChunk 81 23 23 8 104 8 12 cML_refit40_88_v rIL_refit40_88_v 144 23 0 331071 8794292 = (331071, 8794292) := by decide +kernel
private theorem refit40_88_v : pluckerUGFast 81 23 23 8 104 8 = (331071, 8794292) := by
  apply pluckerUGFast_of_chunk cMF_refit40_88_v root_refit40_88_v cm_refit40_88_v rl_refit40_88_v
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, refit40_88_v_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, refit40_88_v_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, refit40_88_v_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, refit40_88_v_3]
  exact refit40_88_v_4
private def cML_refit40_88_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_refit40_88_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135]
private theorem cMF_refit40_88_u : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_refit40_88_u : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_refit40_88_u : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_refit40_88_u := by decide +kernel
private theorem rl_refit40_88_u : buildRInf 2 144 200 1 = rIL_refit40_88_u := by decide +kernel
private theorem refit40_88_u_0 : pluckerChunk 81 23 23 8 104 2 12 cML_refit40_88_u rIL_refit40_88_u 144 26 101 0 0 = (110774, 566744) := by decide +kernel
private theorem refit40_88_u_1 : pluckerChunk 81 23 23 8 104 2 12 cML_refit40_88_u rIL_refit40_88_u 144 26 75 110774 566744 = (305358, 3991662) := by decide +kernel
private theorem refit40_88_u_2 : pluckerChunk 81 23 23 8 104 2 12 cML_refit40_88_u rIL_refit40_88_u 144 26 49 305358 3991662 = (403768, 8135906) := by decide +kernel
private theorem refit40_88_u_3 : pluckerChunk 81 23 23 8 104 2 12 cML_refit40_88_u rIL_refit40_88_u 144 26 23 403768 8135906 = (418313, 9050662) := by decide +kernel
private theorem refit40_88_u_4 : pluckerChunk 81 23 23 8 104 2 12 cML_refit40_88_u rIL_refit40_88_u 144 23 0 418313 9050662 = (418313, 9050662) := by decide +kernel
private theorem refit40_88_u : pluckerUGFast 81 23 23 8 104 2 = (418313, 9050662) := by
  apply pluckerUGFast_of_chunk cMF_refit40_88_u root_refit40_88_u cm_refit40_88_u rl_refit40_88_u
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, refit40_88_u_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, refit40_88_u_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, refit40_88_u_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, refit40_88_u_3]
  exact refit40_88_u_4
theorem refit40_88_checked3101_3200 : proved 3101 3200 refit40_88 := by
  change skewCheck 3101 3200 182 2 ⟨59,81,23,23,8,8,130⟩ = true
  exact skewCheck_of_vals refit40_88_stats refit40_88_rank refit40_88_u refit40_88_v (by decide +kernel)

def refit40_89 : Device := ⟨⟨70,96,28,28,11,19,213⟩, 212, 2⟩
private theorem refit40_89_stats : triStatsFast 96 28 28 11 = (17928, 981846, 317470) := by decide +kernel
private theorem refit40_89_rank_0 : triRankChunk 70 28 28 11 70 27 0 = 224500 := by decide +kernel
private theorem refit40_89_rank_1 : triRankChunk 70 28 28 11 27 0 224500 = 369137 := by decide +kernel
private theorem refit40_89_rank : triRankFastB 70 96 28 28 11 = 369137 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, refit40_89_rank_0]
  exact refit40_89_rank_1
private def cML_refit40_89_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_refit40_89_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem cMF_refit40_89_v : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_refit40_89_v : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_refit40_89_v : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_refit40_89_v := by decide +kernel
private theorem rl_refit40_89_v : buildRInf 19 216 200 1 = rIL_refit40_89_v := by decide +kernel
private theorem refit40_89_v_0 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_89_v rIL_refit40_89_v 216 26 126 0 0 = (113683, 2485907) := by decide +kernel
private theorem refit40_89_v_1 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_89_v rIL_refit40_89_v 216 26 100 113683 2485907 = (388185, 11538697) := by decide +kernel
private theorem refit40_89_v_2 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_89_v rIL_refit40_89_v 216 26 74 388185 11538697 = (519017, 19097448) := by decide +kernel
private theorem refit40_89_v_3 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_89_v rIL_refit40_89_v 216 26 48 519017 19097448 = (532173, 20133206) := by decide +kernel
private theorem refit40_89_v_4 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_89_v rIL_refit40_89_v 216 26 22 532173 20133206 = (532173, 20133206) := by decide +kernel
private theorem refit40_89_v_5 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_89_v rIL_refit40_89_v 216 22 0 532173 20133206 = (532173, 20133206) := by decide +kernel
private theorem refit40_89_v : pluckerUGFast 96 28 28 11 124 19 = (532173, 20133206) := by
  apply pluckerUGFast_of_chunk cMF_refit40_89_v root_refit40_89_v cm_refit40_89_v rl_refit40_89_v
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, refit40_89_v_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, refit40_89_v_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, refit40_89_v_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, refit40_89_v_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, refit40_89_v_4]
  exact refit40_89_v_5
private def cML_refit40_89_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_refit40_89_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201]
private theorem cMF_refit40_89_u : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_refit40_89_u : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_refit40_89_u : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_refit40_89_u := by decide +kernel
private theorem rl_refit40_89_u : buildRInf 2 216 200 1 = rIL_refit40_89_u := by decide +kernel
private theorem refit40_89_u_0 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_89_u rIL_refit40_89_u 216 26 126 0 0 = (143029, 694536) := by decide +kernel
private theorem refit40_89_u_1 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_89_u rIL_refit40_89_u 216 26 100 143029 694536 = (528909, 5879235) := by decide +kernel
private theorem refit40_89_u_2 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_89_u rIL_refit40_89_u 216 26 74 528909 5879235 = (779783, 15172831) := by decide +kernel
private theorem refit40_89_u_3 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_89_u rIL_refit40_89_u 216 26 48 779783 15172831 = (885140, 21634092) := by decide +kernel
private theorem refit40_89_u_4 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_89_u rIL_refit40_89_u 216 26 22 885140 21634092 = (892504, 22233999) := by decide +kernel
private theorem refit40_89_u_5 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_89_u rIL_refit40_89_u 216 22 0 892504 22233999 = (892504, 22233999) := by decide +kernel
private theorem refit40_89_u : pluckerUGFast 96 28 28 11 124 2 = (892504, 22233999) := by
  apply pluckerUGFast_of_chunk cMF_refit40_89_u root_refit40_89_u cm_refit40_89_u rl_refit40_89_u
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, refit40_89_u_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, refit40_89_u_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, refit40_89_u_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, refit40_89_u_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, refit40_89_u_4]
  exact refit40_89_u_5
theorem refit40_89_checked3101_3200 : proved 3101 3200 refit40_89 := by
  change skewCheck 3101 3200 212 2 ⟨70,96,28,28,11,19,213⟩ = true
  exact skewCheck_of_vals refit40_89_stats refit40_89_rank refit40_89_u refit40_89_v (by decide +kernel)

def refit40_90 : Device := ⟨⟨140,191,59,59,26,29,116⟩, 567, 7⟩
private theorem refit40_90_stats : triStatsFast 191 59 59 26 = (149175, 16374519, 5663538) := by decide +kernel
private theorem refit40_90_rank_0 : triRankChunk 140 59 59 26 70 122 0 = 467568 := by decide +kernel
private theorem refit40_90_rank_1 : triRankChunk 140 59 59 26 70 52 467568 = 3942774 := by decide +kernel
private theorem refit40_90_rank_2 : triRankChunk 140 59 59 26 52 0 3942774 = 6082401 := by decide +kernel
private theorem refit40_90_rank : triRankFastB 140 191 59 59 26 = 6082401 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 70 + 122 by decide, triRankChunk_add, Nat.zero_add, refit40_90_rank_0]
  rw [show 122 = 70 + 52 by decide, triRankChunk_add, Nat.zero_add, refit40_90_rank_1]
  exact refit40_90_rank_2
private def cML_refit40_90_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_refit40_90_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811, 857, 904]
private theorem cMF_refit40_90_v : cFastB 59 59 26 250 59 59 = 918 := by decide +kernel
private theorem root_refit40_90_v : Nat.sqrt 918 = 30 := by decide +kernel
private theorem cm_refit40_90_v : buildCMid 59 59 26 250 (nmin (191 + 1) 59) 0 = cML_refit40_90_v := by decide +kernel
private theorem rl_refit40_90_v : buildRInf 29 918 200 1 = rIL_refit40_90_v := by decide +kernel
private theorem refit40_90_v_0 : pluckerChunk 191 59 59 26 250 29 30 cML_refit40_90_v rIL_refit40_90_v 918 26 283 0 0 = (260855, 8303630) := by decide +kernel
private theorem refit40_90_v_1 : pluckerChunk 191 59 59 26 250 29 30 cML_refit40_90_v rIL_refit40_90_v 918 26 257 260855 8303630 = (1772235, 60343728) := by decide +kernel
private theorem refit40_90_v_2 : pluckerChunk 191 59 59 26 250 29 30 cML_refit40_90_v rIL_refit40_90_v 918 26 231 1772235 60343728 = (4539494, 179953067) := by decide +kernel
private theorem refit40_90_v_3 : pluckerChunk 191 59 59 26 250 29 30 cML_refit40_90_v rIL_refit40_90_v 918 26 205 4539494 179953067 = (6791484, 333127972) := by decide +kernel
private theorem refit40_90_v_4 : pluckerChunk 191 59 59 26 250 29 30 cML_refit40_90_v rIL_refit40_90_v 918 26 179 6791484 333127972 = (8422906, 486429289) := by decide +kernel
private theorem refit40_90_v_5 : pluckerChunk 191 59 59 26 250 29 30 cML_refit40_90_v rIL_refit40_90_v 918 26 153 8422906 486429289 = (9433760, 607587482) := by decide +kernel
private theorem refit40_90_v_6 : pluckerChunk 191 59 59 26 250 29 30 cML_refit40_90_v rIL_refit40_90_v 918 26 127 9433760 607587482 = (9834046, 665794536) := by decide +kernel
private theorem refit40_90_v_7 : pluckerChunk 191 59 59 26 250 29 30 cML_refit40_90_v rIL_refit40_90_v 918 26 101 9834046 665794536 = (9860680, 670317856) := by decide +kernel
private theorem refit40_90_v_8 : pluckerChunk 191 59 59 26 250 29 30 cML_refit40_90_v rIL_refit40_90_v 918 26 75 9860680 670317856 = (9860680, 670317856) := by decide +kernel
private theorem refit40_90_v_9 : pluckerChunk 191 59 59 26 250 29 30 cML_refit40_90_v rIL_refit40_90_v 918 26 49 9860680 670317856 = (9860680, 670317856) := by decide +kernel
private theorem refit40_90_v_10 : pluckerChunk 191 59 59 26 250 29 30 cML_refit40_90_v rIL_refit40_90_v 918 26 23 9860680 670317856 = (9860680, 670317856) := by decide +kernel
private theorem refit40_90_v_11 : pluckerChunk 191 59 59 26 250 29 30 cML_refit40_90_v rIL_refit40_90_v 918 23 0 9860680 670317856 = (9860680, 670317856) := by decide +kernel
private theorem refit40_90_v : pluckerUGFast 191 59 59 26 250 29 = (9860680, 670317856) := by
  apply pluckerUGFast_of_chunk cMF_refit40_90_v root_refit40_90_v cm_refit40_90_v rl_refit40_90_v
  rw [show 59 + 250 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_v_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_v_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_v_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_v_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_v_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_v_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_v_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_v_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_v_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_v_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_v_10]
  exact refit40_90_v_11
private def cML_refit40_90_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_refit40_90_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908]
private theorem cMF_refit40_90_u : cFastB 59 59 26 250 59 59 = 918 := by decide +kernel
private theorem root_refit40_90_u : Nat.sqrt 918 = 30 := by decide +kernel
private theorem cm_refit40_90_u : buildCMid 59 59 26 250 (nmin (191 + 1) 59) 0 = cML_refit40_90_u := by decide +kernel
private theorem rl_refit40_90_u : buildRInf 7 918 200 1 = rIL_refit40_90_u := by decide +kernel
private theorem refit40_90_u_0 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_90_u rIL_refit40_90_u 918 26 283 0 0 = (298893, 2938116) := by decide +kernel
private theorem refit40_90_u_1 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_90_u rIL_refit40_90_u 918 26 257 298893 2938116 = (2052801, 24712836) := by decide +kernel
private theorem refit40_90_u_2 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_90_u rIL_refit40_90_u 918 26 231 2052801 24712836 = (5381714, 87966648) := by decide +kernel
private theorem refit40_90_u_3 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_90_u rIL_refit40_90_u 918 26 205 5381714 87966648 = (8308838, 203557092) := by decide +kernel
private theorem refit40_90_u_4 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_90_u rIL_refit40_90_u 918 26 179 8308838 203557092 = (10622448, 353957849) := by decide +kernel
private theorem refit40_90_u_5 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_90_u rIL_refit40_90_u 918 26 153 10622448 353957849 = (12315490, 507689258) := by decide +kernel
private theorem refit40_90_u_6 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_90_u rIL_refit40_90_u 918 26 127 12315490 507689258 = (13387964, 632481783) := by decide +kernel
private theorem refit40_90_u_7 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_90_u rIL_refit40_90_u 918 26 101 13387964 632481783 = (13857546, 698758547) := by decide +kernel
private theorem refit40_90_u_8 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_90_u rIL_refit40_90_u 918 26 75 13857546 698758547 = (13926060, 710008170) := by decide +kernel
private theorem refit40_90_u_9 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_90_u rIL_refit40_90_u 918 26 49 13926060 710008170 = (13926060, 710008170) := by decide +kernel
private theorem refit40_90_u_10 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_90_u rIL_refit40_90_u 918 26 23 13926060 710008170 = (13926060, 710008170) := by decide +kernel
private theorem refit40_90_u_11 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_90_u rIL_refit40_90_u 918 23 0 13926060 710008170 = (13926060, 710008170) := by decide +kernel
private theorem refit40_90_u : pluckerUGFast 191 59 59 26 250 7 = (13926060, 710008170) := by
  apply pluckerUGFast_of_chunk cMF_refit40_90_u root_refit40_90_u cm_refit40_90_u rl_refit40_90_u
  rw [show 59 + 250 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_u_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_u_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_u_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_u_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_u_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_u_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_u_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_u_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_u_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_u_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, refit40_90_u_10]
  exact refit40_90_u_11
theorem refit40_90_checked3101_3200 : proved 3101 3200 refit40_90 := by
  change skewCheck 3101 3200 567 7 ⟨140,191,59,59,26,29,116⟩ = true
  exact skewCheck_of_vals refit40_90_stats refit40_90_rank refit40_90_u refit40_90_v (by decide +kernel)

def refit40_91 : Device := ⟨⟨115,157,48,48,19,21,106⟩, 212, 2⟩
private theorem refit40_91_stats : triStatsFast 157 48 48 19 = (80400, 7243750, 2450280) := by decide +kernel
private theorem refit40_91_rank_0 : triRankChunk 115 48 48 19 70 88 0 = 379647 := by decide +kernel
private theorem refit40_91_rank_1 : triRankChunk 115 48 48 19 70 18 379647 = 2583846 := by decide +kernel
private theorem refit40_91_rank_2 : triRankChunk 115 48 48 19 18 0 2583846 = 2700411 := by decide +kernel
private theorem refit40_91_rank : triRankFastB 115 157 48 48 19 = 2700411 := by
  apply triRankFastB_of_chunk
  rw [show 157 + 1 = 70 + 88 by decide, triRankChunk_add, Nat.zero_add, refit40_91_rank_0]
  rw [show 88 = 70 + 18 by decide, triRankChunk_add, Nat.zero_add, refit40_91_rank_1]
  exact refit40_91_rank_2
private def cML_refit40_91_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_refit40_91_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567]
private theorem cMF_refit40_91_v : cFastB 48 48 19 205 48 48 = 600 := by decide +kernel
private theorem root_refit40_91_v : Nat.sqrt 600 = 24 := by decide +kernel
private theorem cm_refit40_91_v : buildCMid 48 48 19 205 (nmin (157 + 1) 48) 0 = cML_refit40_91_v := by decide +kernel
private theorem rl_refit40_91_v : buildRInf 21 600 200 1 = rIL_refit40_91_v := by decide +kernel
private theorem refit40_91_v_0 : pluckerChunk 157 48 48 19 205 21 24 cML_refit40_91_v rIL_refit40_91_v 600 26 227 0 0 = (215901, 5146266) := by decide +kernel
private theorem refit40_91_v_1 : pluckerChunk 157 48 48 19 205 21 24 cML_refit40_91_v rIL_refit40_91_v 600 26 201 215901 5146266 = (1402935, 37075864) := by decide +kernel
private theorem refit40_91_v_2 : pluckerChunk 157 48 48 19 205 21 24 cML_refit40_91_v rIL_refit40_91_v 600 26 175 1402935 37075864 = (2806080, 98495915) := by decide +kernel
private theorem refit40_91_v_3 : pluckerChunk 157 48 48 19 205 21 24 cML_refit40_91_v rIL_refit40_91_v 600 26 149 2806080 98495915 = (3803622, 167983593) := by decide +kernel
private theorem refit40_91_v_4 : pluckerChunk 157 48 48 19 205 21 24 cML_refit40_91_v rIL_refit40_91_v 600 26 123 3803622 167983593 = (4395564, 224447455) := by decide +kernel
private theorem refit40_91_v_5 : pluckerChunk 157 48 48 19 205 21 24 cML_refit40_91_v rIL_refit40_91_v 600 26 97 4395564 224447455 = (4591906, 248039787) := by decide +kernel
private theorem refit40_91_v_6 : pluckerChunk 157 48 48 19 205 21 24 cML_refit40_91_v rIL_refit40_91_v 600 26 71 4591906 248039787 = (4595988, 248628935) := by decide +kernel
private theorem refit40_91_v_7 : pluckerChunk 157 48 48 19 205 21 24 cML_refit40_91_v rIL_refit40_91_v 600 26 45 4595988 248628935 = (4595988, 248628935) := by decide +kernel
private theorem refit40_91_v_8 : pluckerChunk 157 48 48 19 205 21 24 cML_refit40_91_v rIL_refit40_91_v 600 26 19 4595988 248628935 = (4595988, 248628935) := by decide +kernel
private theorem refit40_91_v_9 : pluckerChunk 157 48 48 19 205 21 24 cML_refit40_91_v rIL_refit40_91_v 600 19 0 4595988 248628935 = (4595988, 248628935) := by decide +kernel
private theorem refit40_91_v : pluckerUGFast 157 48 48 19 205 21 = (4595988, 248628935) := by
  apply pluckerUGFast_of_chunk cMF_refit40_91_v root_refit40_91_v cm_refit40_91_v rl_refit40_91_v
  rw [show 48 + 205 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, refit40_91_v_0]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, refit40_91_v_1]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, refit40_91_v_2]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, refit40_91_v_3]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, refit40_91_v_4]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, refit40_91_v_5]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, refit40_91_v_6]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, refit40_91_v_7]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, refit40_91_v_8]
  exact refit40_91_v_9
private def cML_refit40_91_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_refit40_91_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591]
private theorem cMF_refit40_91_u : cFastB 48 48 19 205 48 48 = 600 := by decide +kernel
private theorem root_refit40_91_u : Nat.sqrt 600 = 24 := by decide +kernel
private theorem cm_refit40_91_u : buildCMid 48 48 19 205 (nmin (157 + 1) 48) 0 = cML_refit40_91_u := by decide +kernel
private theorem rl_refit40_91_u : buildRInf 2 600 200 1 = rIL_refit40_91_u := by decide +kernel
private theorem refit40_91_u_0 : pluckerChunk 157 48 48 19 205 2 24 cML_refit40_91_u rIL_refit40_91_u 600 26 227 0 0 = (248752, 1202284) := by decide +kernel
private theorem refit40_91_u_1 : pluckerChunk 157 48 48 19 205 2 24 cML_refit40_91_u rIL_refit40_91_u 600 26 201 248752 1202284 = (1641636, 11859264) := by decide +kernel
private theorem refit40_91_u_2 : pluckerChunk 157 48 48 19 205 2 24 cML_refit40_91_u rIL_refit40_91_u 600 26 175 1641636 11859264 = (3441752, 45065609) := by decide +kernel
private theorem refit40_91_u_3 : pluckerChunk 157 48 48 19 205 2 24 cML_refit40_91_u rIL_refit40_91_u 600 26 149 3441752 45065609 = (4881659, 104123049) := by decide +kernel
private theorem refit40_91_u_4 : pluckerChunk 157 48 48 19 205 2 24 cML_refit40_91_u rIL_refit40_91_u 600 26 123 4881659 104123049 = (5916667, 173137241) := by decide +kernel
private theorem refit40_91_u_5 : pluckerChunk 157 48 48 19 205 2 24 cML_refit40_91_u rIL_refit40_91_u 600 26 97 5916667 173137241 = (6546075, 231075849) := by decide +kernel
private theorem refit40_91_u_6 : pluckerChunk 157 48 48 19 205 2 24 cML_refit40_91_u rIL_refit40_91_u 600 26 71 6546075 231075849 = (6788148, 259207478) := by decide +kernel
private theorem refit40_91_u_7 : pluckerChunk 157 48 48 19 205 2 24 cML_refit40_91_u rIL_refit40_91_u 600 26 45 6788148 259207478 = (6807765, 261912405) := by decide +kernel
private theorem refit40_91_u_8 : pluckerChunk 157 48 48 19 205 2 24 cML_refit40_91_u rIL_refit40_91_u 600 26 19 6807765 261912405 = (6807765, 261912405) := by decide +kernel
private theorem refit40_91_u_9 : pluckerChunk 157 48 48 19 205 2 24 cML_refit40_91_u rIL_refit40_91_u 600 19 0 6807765 261912405 = (6807765, 261912405) := by decide +kernel
private theorem refit40_91_u : pluckerUGFast 157 48 48 19 205 2 = (6807765, 261912405) := by
  apply pluckerUGFast_of_chunk cMF_refit40_91_u root_refit40_91_u cm_refit40_91_u rl_refit40_91_u
  rw [show 48 + 205 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, refit40_91_u_0]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, refit40_91_u_1]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, refit40_91_u_2]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, refit40_91_u_3]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, refit40_91_u_4]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, refit40_91_u_5]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, refit40_91_u_6]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, refit40_91_u_7]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, refit40_91_u_8]
  exact refit40_91_u_9
theorem refit40_91_checked3101_3200 : proved 3101 3200 refit40_91 := by
  change skewCheck 3101 3200 212 2 ⟨115,157,48,48,19,21,106⟩ = true
  exact skewCheck_of_vals refit40_91_stats refit40_91_rank refit40_91_u refit40_91_v (by decide +kernel)


end Koala7039.Projection.Cases
