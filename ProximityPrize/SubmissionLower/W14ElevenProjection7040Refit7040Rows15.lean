import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows14
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refit40_99 : Device := ⟨⟨33,45,13,13,5,0,65⟩, 70, 0⟩
private theorem refit40_99_stats : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel
private theorem refit40_99_rank_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
private theorem refit40_99_rank : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact refit40_99_rank_0
private def cML_refit40_99_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_refit40_99_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_refit40_99_v : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_refit40_99_v : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_refit40_99_v : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_refit40_99_v := by decide +kernel
private theorem rl_refit40_99_v : buildRInf 0 54 200 1 = rIL_refit40_99_v := by decide +kernel
private theorem refit40_99_v_0 : pluckerChunk 45 13 13 5 58 0 7 cML_refit40_99_v rIL_refit40_99_v 54 26 45 0 0 = (33396, 156656) := by decide +kernel
private theorem refit40_99_v_1 : pluckerChunk 45 13 13 5 58 0 7 cML_refit40_99_v rIL_refit40_99_v 54 26 19 33396 156656 = (54302, 592623) := by decide +kernel
private theorem refit40_99_v_2 : pluckerChunk 45 13 13 5 58 0 7 cML_refit40_99_v rIL_refit40_99_v 54 19 0 54302 592623 = (54628, 605457) := by decide +kernel
private theorem refit40_99_v : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk cMF_refit40_99_v root_refit40_99_v cm_refit40_99_v rl_refit40_99_v
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, refit40_99_v_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, refit40_99_v_1]
  exact refit40_99_v_2
theorem refit40_99_checked3101_3200 : proved 3101 3200 refit40_99 := by
  change skewCheck 3101 3200 70 0 ⟨33,45,13,13,5,0,65⟩ = true
  exact skewCheck_of_vals refit40_99_stats refit40_99_rank refit40_99_v refit40_99_v (by decide +kernel)

def refit40_100 : Device := ⟨⟨32,44,12,12,5,0,79⟩, 70, 0⟩
private theorem refit40_100_stats : triStatsFast 44 12 12 5 = (1872, 46604, 14155) := by decide +kernel
private theorem refit40_100_rank_0 : triRankChunk 32 12 12 5 45 0 0 = 18003 := by decide +kernel
private theorem refit40_100_rank : triRankFastB 32 44 12 12 5 = 18003 := by
  apply triRankFastB_of_chunk
  exact refit40_100_rank_0
private def cML_refit40_100_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_refit40_100_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_refit40_100_v : cFastB 12 12 5 56 12 12 = 48 := by decide +kernel
private theorem root_refit40_100_v : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_refit40_100_v : buildCMid 12 12 5 56 (nmin (44 + 1) 12) 0 = cML_refit40_100_v := by decide +kernel
private theorem rl_refit40_100_v : buildRInf 0 48 200 1 = rIL_refit40_100_v := by decide +kernel
private theorem refit40_100_v_0 : pluckerChunk 44 12 12 5 56 0 6 cML_refit40_100_v rIL_refit40_100_v 48 26 42 0 0 = (29793, 148931) := by decide +kernel
private theorem refit40_100_v_1 : pluckerChunk 44 12 12 5 56 0 6 cML_refit40_100_v rIL_refit40_100_v 48 26 16 29793 148931 = (46485, 508195) := by decide +kernel
private theorem refit40_100_v_2 : pluckerChunk 44 12 12 5 56 0 6 cML_refit40_100_v rIL_refit40_100_v 48 16 0 46485 508195 = (46604, 512957) := by decide +kernel
private theorem refit40_100_v : pluckerUGFast 44 12 12 5 56 0 = (46604, 512957) := by
  apply pluckerUGFast_of_chunk cMF_refit40_100_v root_refit40_100_v cm_refit40_100_v rl_refit40_100_v
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, refit40_100_v_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, refit40_100_v_1]
  exact refit40_100_v_2
theorem refit40_100_checked3101_3200 : proved 3101 3200 refit40_100 := by
  change skewCheck 3101 3200 70 0 ⟨32,44,12,12,5,0,79⟩ = true
  exact skewCheck_of_vals refit40_100_stats refit40_100_rank refit40_100_v refit40_100_v (by decide +kernel)

def refit40_101 : Device := ⟨⟨51,70,20,20,7,4,89⟩, 212, 2⟩
private theorem refit40_101_stats : triStatsFast 70 20 20 7 = (6832, 272076, 84700) := by decide +kernel
private theorem refit40_101_rank_0 : triRankChunk 51 20 20 7 70 1 0 = 103241 := by decide +kernel
private theorem refit40_101_rank_1 : triRankChunk 51 20 20 7 1 0 103241 = 103292 := by decide +kernel
private theorem refit40_101_rank : triRankFastB 51 70 20 20 7 = 103292 := by
  apply triRankFastB_of_chunk
  rw [show 70 + 1 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, refit40_101_rank_0]
  exact refit40_101_rank_1
private def cML_refit40_101_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refit40_101_v : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102]
private theorem cMF_refit40_101_v : cFastB 20 20 7 90 20 20 = 112 := by decide +kernel
private theorem root_refit40_101_v : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refit40_101_v : buildCMid 20 20 7 90 (nmin (70 + 1) 20) 0 = cML_refit40_101_v := by decide +kernel
private theorem rl_refit40_101_v : buildRInf 4 112 200 1 = rIL_refit40_101_v := by decide +kernel
private theorem refit40_101_v_0 : pluckerChunk 70 20 20 7 90 4 10 cML_refit40_101_v rIL_refit40_101_v 112 26 84 0 0 = (81451, 627221) := by decide +kernel
private theorem refit40_101_v_1 : pluckerChunk 70 20 20 7 90 4 10 cML_refit40_101_v rIL_refit40_101_v 112 26 58 81451 627221 = (186736, 3090460) := by decide +kernel
private theorem refit40_101_v_2 : pluckerChunk 70 20 20 7 90 4 10 cML_refit40_101_v rIL_refit40_101_v 112 26 32 186736 3090460 = (217494, 4512283) := by decide +kernel
private theorem refit40_101_v_3 : pluckerChunk 70 20 20 7 90 4 10 cML_refit40_101_v rIL_refit40_101_v 112 26 6 217494 4512283 = (217535, 4515039) := by decide +kernel
private theorem refit40_101_v_4 : pluckerChunk 70 20 20 7 90 4 10 cML_refit40_101_v rIL_refit40_101_v 112 6 0 217535 4515039 = (217535, 4515039) := by decide +kernel
private theorem refit40_101_v : pluckerUGFast 70 20 20 7 90 4 = (217535, 4515039) := by
  apply pluckerUGFast_of_chunk cMF_refit40_101_v root_refit40_101_v cm_refit40_101_v rl_refit40_101_v
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, refit40_101_v_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, refit40_101_v_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, refit40_101_v_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, refit40_101_v_3]
  exact refit40_101_v_4
private def cML_refit40_101_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refit40_101_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem cMF_refit40_101_u : cFastB 20 20 7 90 20 20 = 112 := by decide +kernel
private theorem root_refit40_101_u : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refit40_101_u : buildCMid 20 20 7 90 (nmin (70 + 1) 20) 0 = cML_refit40_101_u := by decide +kernel
private theorem rl_refit40_101_u : buildRInf 2 112 200 1 = rIL_refit40_101_u := by decide +kernel
private theorem refit40_101_u_0 : pluckerChunk 70 20 20 7 90 2 10 cML_refit40_101_u rIL_refit40_101_u 112 26 84 0 0 = (84686, 469176) := by decide +kernel
private theorem refit40_101_u_1 : pluckerChunk 70 20 20 7 90 2 10 cML_refit40_101_u rIL_refit40_101_u 112 26 58 84686 469176 = (199614, 2788161) := by decide +kernel
private theorem refit40_101_u_2 : pluckerChunk 70 20 20 7 90 2 10 cML_refit40_101_u rIL_refit40_101_u 112 26 32 199614 2788161 = (239503, 4526989) := by decide +kernel
private theorem refit40_101_u_3 : pluckerChunk 70 20 20 7 90 2 10 cML_refit40_101_u rIL_refit40_101_u 112 26 6 239503 4526989 = (240073, 4563012) := by decide +kernel
private theorem refit40_101_u_4 : pluckerChunk 70 20 20 7 90 2 10 cML_refit40_101_u rIL_refit40_101_u 112 6 0 240073 4563012 = (240073, 4563012) := by decide +kernel
private theorem refit40_101_u : pluckerUGFast 70 20 20 7 90 2 = (240073, 4563012) := by
  apply pluckerUGFast_of_chunk cMF_refit40_101_u root_refit40_101_u cm_refit40_101_u rl_refit40_101_u
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, refit40_101_u_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, refit40_101_u_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, refit40_101_u_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, refit40_101_u_3]
  exact refit40_101_u_4
theorem refit40_101_checked3101_3200 : proved 3101 3200 refit40_101 := by
  change skewCheck 3101 3200 212 2 ⟨51,70,20,20,7,4,89⟩ = true
  exact skewCheck_of_vals refit40_101_stats refit40_101_rank refit40_101_u refit40_101_v (by decide +kernel)

def refit40_102 : Device := ⟨⟨52,71,21,21,8,9,227⟩, 189, 2⟩
private theorem refit40_102_stats : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem refit40_102_rank_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem refit40_102_rank_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
private theorem refit40_102_rank : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, refit40_102_rank_0]
  exact refit40_102_rank_1
private def cML_refit40_102_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_refit40_102_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121]
private theorem cMF_refit40_102_v : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_refit40_102_v : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_refit40_102_v : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_refit40_102_v := by decide +kernel
private theorem rl_refit40_102_v : buildRInf 9 126 200 1 = rIL_refit40_102_v := by decide +kernel
private theorem refit40_102_v_0 : pluckerChunk 71 21 21 8 92 9 11 cML_refit40_102_v rIL_refit40_102_v 126 26 87 0 0 = (79624, 1000668) := by decide +kernel
private theorem refit40_102_v_1 : pluckerChunk 71 21 21 8 92 9 11 cML_refit40_102_v rIL_refit40_102_v 126 26 61 79624 1000668 = (183442, 3932077) := by decide +kernel
private theorem refit40_102_v_2 : pluckerChunk 71 21 21 8 92 9 11 cML_refit40_102_v rIL_refit40_102_v 126 26 35 183442 3932077 = (206060, 5063397) := by decide +kernel
private theorem refit40_102_v_3 : pluckerChunk 71 21 21 8 92 9 11 cML_refit40_102_v rIL_refit40_102_v 126 26 9 206060 5063397 = (206060, 5063397) := by decide +kernel
private theorem refit40_102_v_4 : pluckerChunk 71 21 21 8 92 9 11 cML_refit40_102_v rIL_refit40_102_v 126 9 0 206060 5063397 = (206060, 5063397) := by decide +kernel
private theorem refit40_102_v : pluckerUGFast 71 21 21 8 92 9 = (206060, 5063397) := by
  apply pluckerUGFast_of_chunk cMF_refit40_102_v root_refit40_102_v cm_refit40_102_v rl_refit40_102_v
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, refit40_102_v_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, refit40_102_v_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, refit40_102_v_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, refit40_102_v_3]
  exact refit40_102_v_4
private def cML_refit40_102_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_refit40_102_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_refit40_102_u : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_refit40_102_u : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_refit40_102_u : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_refit40_102_u := by decide +kernel
private theorem rl_refit40_102_u : buildRInf 2 126 200 1 = rIL_refit40_102_u := by decide +kernel
private theorem refit40_102_u_0 : pluckerChunk 71 21 21 8 92 2 11 cML_refit40_102_u rIL_refit40_102_u 126 26 87 0 0 = (91079, 482358) := by decide +kernel
private theorem refit40_102_u_1 : pluckerChunk 71 21 21 8 92 2 11 cML_refit40_102_u rIL_refit40_102_u 126 26 61 91079 482358 = (226043, 3049620) := by decide +kernel
private theorem refit40_102_u_2 : pluckerChunk 71 21 21 8 92 2 11 cML_refit40_102_u rIL_refit40_102_u 126 26 35 226043 3049620 = (276589, 5204221) := by decide +kernel
private theorem refit40_102_u_3 : pluckerChunk 71 21 21 8 92 2 11 cML_refit40_102_u rIL_refit40_102_u 126 26 9 276589 5204221 = (277964, 5289605) := by decide +kernel
private theorem refit40_102_u_4 : pluckerChunk 71 21 21 8 92 2 11 cML_refit40_102_u rIL_refit40_102_u 126 9 0 277964 5289605 = (277964, 5289605) := by decide +kernel
private theorem refit40_102_u : pluckerUGFast 71 21 21 8 92 2 = (277964, 5289605) := by
  apply pluckerUGFast_of_chunk cMF_refit40_102_u root_refit40_102_u cm_refit40_102_u rl_refit40_102_u
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, refit40_102_u_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, refit40_102_u_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, refit40_102_u_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, refit40_102_u_3]
  exact refit40_102_u_4
theorem refit40_102_checked3101_3200 : proved 3101 3200 refit40_102 := by
  change skewCheck 3101 3200 189 2 ⟨52,71,21,21,8,9,227⟩ = true
  exact skewCheck_of_vals refit40_102_stats refit40_102_rank refit40_102_u refit40_102_v (by decide +kernel)

def refit40_103 : Device := ⟨⟨51,70,20,20,7,6,134⟩, 212, 2⟩
private theorem refit40_103_stats : triStatsFast 70 20 20 7 = (6832, 272076, 84700) := by decide +kernel
private theorem refit40_103_rank_0 : triRankChunk 51 20 20 7 70 1 0 = 103241 := by decide +kernel
private theorem refit40_103_rank_1 : triRankChunk 51 20 20 7 1 0 103241 = 103292 := by decide +kernel
private theorem refit40_103_rank : triRankFastB 51 70 20 20 7 = 103292 := by
  apply triRankFastB_of_chunk
  rw [show 70 + 1 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, refit40_103_rank_0]
  exact refit40_103_rank_1
private def cML_refit40_103_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refit40_103_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106]
private theorem cMF_refit40_103_v : cFastB 20 20 7 90 20 20 = 112 := by decide +kernel
private theorem root_refit40_103_v : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refit40_103_v : buildCMid 20 20 7 90 (nmin (70 + 1) 20) 0 = cML_refit40_103_v := by decide +kernel
private theorem rl_refit40_103_v : buildRInf 6 112 200 1 = rIL_refit40_103_v := by decide +kernel
private theorem refit40_103_v_0 : pluckerChunk 70 20 20 7 90 6 10 cML_refit40_103_v rIL_refit40_103_v 112 26 84 0 0 = (78300, 768150) := by decide +kernel
private theorem refit40_103_v_1 : pluckerChunk 70 20 20 7 90 6 10 cML_refit40_103_v rIL_refit40_103_v 112 26 58 78300 768150 = (175852, 3302864) := by decide +kernel
private theorem refit40_103_v_2 : pluckerChunk 70 20 20 7 90 6 10 cML_refit40_103_v rIL_refit40_103_v 112 26 32 175852 3302864 = (199967, 4464415) := by decide +kernel
private theorem refit40_103_v_3 : pluckerChunk 70 20 20 7 90 6 10 cML_refit40_103_v rIL_refit40_103_v 112 26 6 199967 4464415 = (199967, 4464415) := by decide +kernel
private theorem refit40_103_v_4 : pluckerChunk 70 20 20 7 90 6 10 cML_refit40_103_v rIL_refit40_103_v 112 6 0 199967 4464415 = (199967, 4464415) := by decide +kernel
private theorem refit40_103_v : pluckerUGFast 70 20 20 7 90 6 = (199967, 4464415) := by
  apply pluckerUGFast_of_chunk cMF_refit40_103_v root_refit40_103_v cm_refit40_103_v rl_refit40_103_v
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, refit40_103_v_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, refit40_103_v_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, refit40_103_v_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, refit40_103_v_3]
  exact refit40_103_v_4
private def cML_refit40_103_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refit40_103_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem cMF_refit40_103_u : cFastB 20 20 7 90 20 20 = 112 := by decide +kernel
private theorem root_refit40_103_u : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refit40_103_u : buildCMid 20 20 7 90 (nmin (70 + 1) 20) 0 = cML_refit40_103_u := by decide +kernel
private theorem rl_refit40_103_u : buildRInf 2 112 200 1 = rIL_refit40_103_u := by decide +kernel
private theorem refit40_103_u_0 : pluckerChunk 70 20 20 7 90 2 10 cML_refit40_103_u rIL_refit40_103_u 112 26 84 0 0 = (84686, 469176) := by decide +kernel
private theorem refit40_103_u_1 : pluckerChunk 70 20 20 7 90 2 10 cML_refit40_103_u rIL_refit40_103_u 112 26 58 84686 469176 = (199614, 2788161) := by decide +kernel
private theorem refit40_103_u_2 : pluckerChunk 70 20 20 7 90 2 10 cML_refit40_103_u rIL_refit40_103_u 112 26 32 199614 2788161 = (239503, 4526989) := by decide +kernel
private theorem refit40_103_u_3 : pluckerChunk 70 20 20 7 90 2 10 cML_refit40_103_u rIL_refit40_103_u 112 26 6 239503 4526989 = (240073, 4563012) := by decide +kernel
private theorem refit40_103_u_4 : pluckerChunk 70 20 20 7 90 2 10 cML_refit40_103_u rIL_refit40_103_u 112 6 0 240073 4563012 = (240073, 4563012) := by decide +kernel
private theorem refit40_103_u : pluckerUGFast 70 20 20 7 90 2 = (240073, 4563012) := by
  apply pluckerUGFast_of_chunk cMF_refit40_103_u root_refit40_103_u cm_refit40_103_u rl_refit40_103_u
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, refit40_103_u_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, refit40_103_u_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, refit40_103_u_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, refit40_103_u_3]
  exact refit40_103_u_4
theorem refit40_103_checked3101_3200 : proved 3101 3200 refit40_103 := by
  change skewCheck 3101 3200 212 2 ⟨51,70,20,20,7,6,134⟩ = true
  exact skewCheck_of_vals refit40_103_stats refit40_103_rank refit40_103_u refit40_103_v (by decide +kernel)

def refit40_104 : Device := ⟨⟨70,96,28,28,11,19,179⟩, 257, 2⟩
private theorem refit40_104_stats : triStatsFast 96 28 28 11 = (17928, 981846, 317470) := by decide +kernel
private theorem refit40_104_rank_0 : triRankChunk 70 28 28 11 70 27 0 = 224500 := by decide +kernel
private theorem refit40_104_rank_1 : triRankChunk 70 28 28 11 27 0 224500 = 369137 := by decide +kernel
private theorem refit40_104_rank : triRankFastB 70 96 28 28 11 = 369137 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, refit40_104_rank_0]
  exact refit40_104_rank_1
private def cML_refit40_104_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_refit40_104_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem cMF_refit40_104_v : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_refit40_104_v : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_refit40_104_v : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_refit40_104_v := by decide +kernel
private theorem rl_refit40_104_v : buildRInf 19 216 200 1 = rIL_refit40_104_v := by decide +kernel
private theorem refit40_104_v_0 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_104_v rIL_refit40_104_v 216 26 126 0 0 = (113683, 2485907) := by decide +kernel
private theorem refit40_104_v_1 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_104_v rIL_refit40_104_v 216 26 100 113683 2485907 = (388185, 11538697) := by decide +kernel
private theorem refit40_104_v_2 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_104_v rIL_refit40_104_v 216 26 74 388185 11538697 = (519017, 19097448) := by decide +kernel
private theorem refit40_104_v_3 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_104_v rIL_refit40_104_v 216 26 48 519017 19097448 = (532173, 20133206) := by decide +kernel
private theorem refit40_104_v_4 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_104_v rIL_refit40_104_v 216 26 22 532173 20133206 = (532173, 20133206) := by decide +kernel
private theorem refit40_104_v_5 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_104_v rIL_refit40_104_v 216 22 0 532173 20133206 = (532173, 20133206) := by decide +kernel
private theorem refit40_104_v : pluckerUGFast 96 28 28 11 124 19 = (532173, 20133206) := by
  apply pluckerUGFast_of_chunk cMF_refit40_104_v root_refit40_104_v cm_refit40_104_v rl_refit40_104_v
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, refit40_104_v_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, refit40_104_v_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, refit40_104_v_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, refit40_104_v_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, refit40_104_v_4]
  exact refit40_104_v_5
private def cML_refit40_104_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_refit40_104_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201]
private theorem cMF_refit40_104_u : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_refit40_104_u : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_refit40_104_u : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_refit40_104_u := by decide +kernel
private theorem rl_refit40_104_u : buildRInf 2 216 200 1 = rIL_refit40_104_u := by decide +kernel
private theorem refit40_104_u_0 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_104_u rIL_refit40_104_u 216 26 126 0 0 = (143029, 694536) := by decide +kernel
private theorem refit40_104_u_1 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_104_u rIL_refit40_104_u 216 26 100 143029 694536 = (528909, 5879235) := by decide +kernel
private theorem refit40_104_u_2 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_104_u rIL_refit40_104_u 216 26 74 528909 5879235 = (779783, 15172831) := by decide +kernel
private theorem refit40_104_u_3 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_104_u rIL_refit40_104_u 216 26 48 779783 15172831 = (885140, 21634092) := by decide +kernel
private theorem refit40_104_u_4 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_104_u rIL_refit40_104_u 216 26 22 885140 21634092 = (892504, 22233999) := by decide +kernel
private theorem refit40_104_u_5 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_104_u rIL_refit40_104_u 216 22 0 892504 22233999 = (892504, 22233999) := by decide +kernel
private theorem refit40_104_u : pluckerUGFast 96 28 28 11 124 2 = (892504, 22233999) := by
  apply pluckerUGFast_of_chunk cMF_refit40_104_u root_refit40_104_u cm_refit40_104_u rl_refit40_104_u
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, refit40_104_u_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, refit40_104_u_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, refit40_104_u_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, refit40_104_u_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, refit40_104_u_4]
  exact refit40_104_u_5
theorem refit40_104_checked3101_3200 : proved 3101 3200 refit40_104 := by
  change skewCheck 3101 3200 257 2 ⟨70,96,28,28,11,19,179⟩ = true
  exact skewCheck_of_vals refit40_104_stats refit40_104_rank refit40_104_u refit40_104_v (by decide +kernel)

def refit40_105 : Device := ⟨⟨123,168,51,51,23,46,178⟩, 343, 3⟩
private theorem refit40_105_stats : triStatsFast 168 51 51 23 = (99876, 9621968, 3283292) := by decide +kernel
private theorem refit40_105_rank_0 : triRankChunk 123 51 51 23 70 99 0 = 402914 := by decide +kernel
private theorem refit40_105_rank_1 : triRankChunk 123 51 51 23 70 29 402914 = 3131211 := by decide +kernel
private theorem refit40_105_rank_2 : triRankChunk 123 51 51 23 29 0 3131211 = 3586341 := by decide +kernel
private theorem refit40_105_rank : triRankFastB 123 168 51 51 23 = 3586341 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 70 + 99 by decide, triRankChunk_add, Nat.zero_add, refit40_105_rank_0]
  rw [show 99 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, refit40_105_rank_1]
  exact refit40_105_rank_2
private def cML_refit40_105_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_refit40_105_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675]
private theorem cMF_refit40_105_v : cFastB 51 51 23 219 51 51 = 696 := by decide +kernel
private theorem root_refit40_105_v : Nat.sqrt 696 = 26 := by decide +kernel
private theorem cm_refit40_105_v : buildCMid 51 51 23 219 (nmin (168 + 1) 51) 0 = cML_refit40_105_v := by decide +kernel
private theorem rl_refit40_105_v : buildRInf 46 696 200 1 = rIL_refit40_105_v := by decide +kernel
private theorem refit40_105_v_0 : pluckerChunk 168 51 51 23 219 46 26 cML_refit40_105_v rIL_refit40_105_v 696 26 244 0 0 = (191695, 9362205) := by decide +kernel
private theorem refit40_105_v_1 : pluckerChunk 168 51 51 23 219 46 26 cML_refit40_105_v rIL_refit40_105_v 696 26 218 191695 9362205 = (1260748, 64416859) := by decide +kernel
private theorem refit40_105_v_2 : pluckerChunk 168 51 51 23 219 46 26 cML_refit40_105_v rIL_refit40_105_v 696 26 192 1260748 64416859 = (2659814, 156590387) := by decide +kernel
private theorem refit40_105_v_3 : pluckerChunk 168 51 51 23 219 46 26 cML_refit40_105_v rIL_refit40_105_v 696 26 166 2659814 156590387 = (3588248, 241765243) := by decide +kernel
private theorem refit40_105_v_4 : pluckerChunk 168 51 51 23 219 46 26 cML_refit40_105_v rIL_refit40_105_v 696 26 140 3588248 241765243 = (4046442, 295498514) := by decide +kernel
private theorem refit40_105_v_5 : pluckerChunk 168 51 51 23 219 46 26 cML_refit40_105_v rIL_refit40_105_v 696 26 114 4046442 295498514 = (4116809, 305409018) := by decide +kernel
private theorem refit40_105_v_6 : pluckerChunk 168 51 51 23 219 46 26 cML_refit40_105_v rIL_refit40_105_v 696 26 88 4116809 305409018 = (4116809, 305409018) := by decide +kernel
private theorem refit40_105_v_7 : pluckerChunk 168 51 51 23 219 46 26 cML_refit40_105_v rIL_refit40_105_v 696 26 62 4116809 305409018 = (4116809, 305409018) := by decide +kernel
private theorem refit40_105_v_8 : pluckerChunk 168 51 51 23 219 46 26 cML_refit40_105_v rIL_refit40_105_v 696 26 36 4116809 305409018 = (4116809, 305409018) := by decide +kernel
private theorem refit40_105_v_9 : pluckerChunk 168 51 51 23 219 46 26 cML_refit40_105_v rIL_refit40_105_v 696 26 10 4116809 305409018 = (4116809, 305409018) := by decide +kernel
private theorem refit40_105_v_10 : pluckerChunk 168 51 51 23 219 46 26 cML_refit40_105_v rIL_refit40_105_v 696 10 0 4116809 305409018 = (4116809, 305409018) := by decide +kernel
private theorem refit40_105_v : pluckerUGFast 168 51 51 23 219 46 = (4116809, 305409018) := by
  apply pluckerUGFast_of_chunk cMF_refit40_105_v root_refit40_105_v cm_refit40_105_v rl_refit40_105_v
  rw [show 51 + 219 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, refit40_105_v_0]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, refit40_105_v_1]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, refit40_105_v_2]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, refit40_105_v_3]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, refit40_105_v_4]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, refit40_105_v_5]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, refit40_105_v_6]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, refit40_105_v_7]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, refit40_105_v_8]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, refit40_105_v_9]
  exact refit40_105_v_10
private def cML_refit40_105_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_refit40_105_u : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684]
private theorem cMF_refit40_105_u : cFastB 51 51 23 219 51 51 = 696 := by decide +kernel
private theorem root_refit40_105_u : Nat.sqrt 696 = 26 := by decide +kernel
private theorem cm_refit40_105_u : buildCMid 51 51 23 219 (nmin (168 + 1) 51) 0 = cML_refit40_105_u := by decide +kernel
private theorem rl_refit40_105_u : buildRInf 3 696 200 1 = rIL_refit40_105_u := by decide +kernel
private theorem refit40_105_u_0 : pluckerChunk 168 51 51 23 219 3 26 cML_refit40_105_u rIL_refit40_105_u 696 26 244 0 0 = (266042, 1551556) := by decide +kernel
private theorem refit40_105_u_1 : pluckerChunk 168 51 51 23 219 3 26 cML_refit40_105_u rIL_refit40_105_u 696 26 218 266042 1551556 = (1808623, 14569944) := by decide +kernel
private theorem refit40_105_u_2 : pluckerChunk 168 51 51 23 219 3 26 cML_refit40_105_u rIL_refit40_105_u 696 26 192 1808623 14569944 = (4083612, 54784303) := by decide +kernel
private theorem refit40_105_u_3 : pluckerChunk 168 51 51 23 219 3 26 cML_refit40_105_u rIL_refit40_105_u 696 26 166 4083612 54784303 = (5952916, 128783592) := by decide +kernel
private theorem refit40_105_u_4 : pluckerChunk 168 51 51 23 219 3 26 cML_refit40_105_u rIL_refit40_105_u 696 26 140 5952916 128783592 = (7353718, 220151960) := by decide +kernel
private theorem refit40_105_u_5 : pluckerChunk 168 51 51 23 219 3 26 cML_refit40_105_u rIL_refit40_105_u 696 26 114 7353718 220151960 = (8284024, 304612960) := by decide +kernel
private theorem refit40_105_u_6 : pluckerChunk 168 51 51 23 219 3 26 cML_refit40_105_u rIL_refit40_105_u 696 26 88 8284024 304612960 = (8747689, 358201437) := by decide +kernel
private theorem refit40_105_u_7 : pluckerChunk 168 51 51 23 219 3 26 cML_refit40_105_u rIL_refit40_105_u 696 26 62 8747689 358201437 = (8845553, 371753638) := by decide +kernel
private theorem refit40_105_u_8 : pluckerChunk 168 51 51 23 219 3 26 cML_refit40_105_u rIL_refit40_105_u 696 26 36 8845553 371753638 = (8845729, 371782343) := by decide +kernel
private theorem refit40_105_u_9 : pluckerChunk 168 51 51 23 219 3 26 cML_refit40_105_u rIL_refit40_105_u 696 26 10 8845729 371782343 = (8845729, 371782343) := by decide +kernel
private theorem refit40_105_u_10 : pluckerChunk 168 51 51 23 219 3 26 cML_refit40_105_u rIL_refit40_105_u 696 10 0 8845729 371782343 = (8845729, 371782343) := by decide +kernel
private theorem refit40_105_u : pluckerUGFast 168 51 51 23 219 3 = (8845729, 371782343) := by
  apply pluckerUGFast_of_chunk cMF_refit40_105_u root_refit40_105_u cm_refit40_105_u rl_refit40_105_u
  rw [show 51 + 219 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, refit40_105_u_0]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, refit40_105_u_1]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, refit40_105_u_2]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, refit40_105_u_3]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, refit40_105_u_4]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, refit40_105_u_5]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, refit40_105_u_6]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, refit40_105_u_7]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, refit40_105_u_8]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, refit40_105_u_9]
  exact refit40_105_u_10
theorem refit40_105_checked3101_3200 : proved 3101 3200 refit40_105 := by
  change skewCheck 3101 3200 343 3 ⟨123,168,51,51,23,46,178⟩ = true
  exact skewCheck_of_vals refit40_105_stats refit40_105_rank refit40_105_u refit40_105_v (by decide +kernel)


end Koala7039.Projection.Cases
