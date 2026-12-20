import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows13
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refit40_92 : Device := ⟨⟨62,85,25,25,10,8,85⟩, 212, 2⟩
private theorem refit40_92_stats : triStatsFast 85 25 25 10 = (12936, 627880, 204710) := by decide +kernel
private theorem refit40_92_rank_0 : triRankChunk 62 25 25 10 70 16 0 = 196305 := by decide +kernel
private theorem refit40_92_rank_1 : triRankChunk 62 25 25 10 16 0 196305 = 236037 := by decide +kernel
private theorem refit40_92_rank : triRankFastB 62 85 25 25 10 = 236037 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, refit40_92_rank_0]
  exact refit40_92_rank_1
private def cML_refit40_92_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_refit40_92_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_refit40_92_v : cFastB 25 25 10 110 25 25 = 176 := by decide +kernel
private theorem root_refit40_92_v : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_refit40_92_v : buildCMid 25 25 10 110 (nmin (85 + 1) 25) 0 = cML_refit40_92_v := by decide +kernel
private theorem rl_refit40_92_v : buildRInf 8 176 200 1 = rIL_refit40_92_v := by decide +kernel
private theorem refit40_92_v_0 : pluckerChunk 85 25 25 10 110 8 13 cML_refit40_92_v rIL_refit40_92_v 176 26 109 0 0 = (112995, 1231617) := by decide +kernel
private theorem refit40_92_v_1 : pluckerChunk 85 25 25 10 110 8 13 cML_refit40_92_v rIL_refit40_92_v 176 26 83 112995 1231617 = (335248, 6551907) := by decide +kernel
private theorem refit40_92_v_2 : pluckerChunk 85 25 25 10 110 8 13 cML_refit40_92_v rIL_refit40_92_v 176 26 57 335248 6551907 = (438624, 11591377) := by decide +kernel
private theorem refit40_92_v_3 : pluckerChunk 85 25 25 10 110 8 13 cML_refit40_92_v rIL_refit40_92_v 176 26 31 438624 11591377 = (448114, 12248772) := by decide +kernel
private theorem refit40_92_v_4 : pluckerChunk 85 25 25 10 110 8 13 cML_refit40_92_v rIL_refit40_92_v 176 26 5 448114 12248772 = (448114, 12248772) := by decide +kernel
private theorem refit40_92_v_5 : pluckerChunk 85 25 25 10 110 8 13 cML_refit40_92_v rIL_refit40_92_v 176 5 0 448114 12248772 = (448114, 12248772) := by decide +kernel
private theorem refit40_92_v : pluckerUGFast 85 25 25 10 110 8 = (448114, 12248772) := by
  apply pluckerUGFast_of_chunk cMF_refit40_92_v root_refit40_92_v cm_refit40_92_v rl_refit40_92_v
  rw [show 25 + 110 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, refit40_92_v_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, refit40_92_v_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, refit40_92_v_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, refit40_92_v_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, refit40_92_v_4]
  exact refit40_92_v_5
private def cML_refit40_92_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_refit40_92_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem cMF_refit40_92_u : cFastB 25 25 10 110 25 25 = 176 := by decide +kernel
private theorem root_refit40_92_u : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_refit40_92_u : buildCMid 25 25 10 110 (nmin (85 + 1) 25) 0 = cML_refit40_92_u := by decide +kernel
private theorem rl_refit40_92_u : buildRInf 2 176 200 1 = rIL_refit40_92_u := by decide +kernel
private theorem refit40_92_u_0 : pluckerChunk 85 25 25 10 110 2 13 cML_refit40_92_u rIL_refit40_92_u 176 26 109 0 0 = (123303, 602833) := by decide +kernel
private theorem refit40_92_u_1 : pluckerChunk 85 25 25 10 110 2 13 cML_refit40_92_u rIL_refit40_92_u 176 26 83 123303 602833 = (385016, 4672836) := by decide +kernel
private theorem refit40_92_u_2 : pluckerChunk 85 25 25 10 110 2 13 cML_refit40_92_u rIL_refit40_92_u 176 26 57 385016 4672836 = (530850, 10483472) := by decide +kernel
private theorem refit40_92_u_3 : pluckerChunk 85 25 25 10 110 2 13 cML_refit40_92_u rIL_refit40_92_u 176 26 31 530850 10483472 = (565018, 12598513) := by decide +kernel
private theorem refit40_92_u_4 : pluckerChunk 85 25 25 10 110 2 13 cML_refit40_92_u rIL_refit40_92_u 176 26 5 565018 12598513 = (565021, 12598766) := by decide +kernel
private theorem refit40_92_u_5 : pluckerChunk 85 25 25 10 110 2 13 cML_refit40_92_u rIL_refit40_92_u 176 5 0 565021 12598766 = (565021, 12598766) := by decide +kernel
private theorem refit40_92_u : pluckerUGFast 85 25 25 10 110 2 = (565021, 12598766) := by
  apply pluckerUGFast_of_chunk cMF_refit40_92_u root_refit40_92_u cm_refit40_92_u rl_refit40_92_u
  rw [show 25 + 110 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, refit40_92_u_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, refit40_92_u_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, refit40_92_u_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, refit40_92_u_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, refit40_92_u_4]
  exact refit40_92_u_5
theorem refit40_92_checked3101_3200 : proved 3101 3200 refit40_92 := by
  change skewCheck 3101 3200 212 2 ⟨62,85,25,25,10,8,85⟩ = true
  exact skewCheck_of_vals refit40_92_stats refit40_92_rank refit40_92_u refit40_92_v (by decide +kernel)

def refit40_93 : Device := ⟨⟨54,74,22,22,8,4,71⟩, 212, 2⟩
private theorem refit40_93_stats : triStatsFast 74 22 22 8 = (8640, 365490, 118500) := by decide +kernel
private theorem refit40_93_rank_0 : triRankChunk 54 22 22 8 70 5 0 = 135734 := by decide +kernel
private theorem refit40_93_rank_1 : triRankChunk 54 22 22 8 5 0 135734 = 137519 := by decide +kernel
private theorem refit40_93_rank : triRankFastB 54 74 22 22 8 = 137519 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, refit40_93_rank_0]
  exact refit40_93_rank_1
private def cML_refit40_93_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_refit40_93_v : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126]
private theorem cMF_refit40_93_v : cFastB 22 22 8 96 22 22 = 135 := by decide +kernel
private theorem root_refit40_93_v : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_refit40_93_v : buildCMid 22 22 8 96 (nmin (74 + 1) 22) 0 = cML_refit40_93_v := by decide +kernel
private theorem rl_refit40_93_v : buildRInf 4 135 200 1 = rIL_refit40_93_v := by decide +kernel
private theorem refit40_93_v_0 : pluckerChunk 74 22 22 8 96 4 11 cML_refit40_93_v rIL_refit40_93_v 135 26 92 0 0 = (94493, 686993) := by decide +kernel
private theorem refit40_93_v_1 : pluckerChunk 74 22 22 8 96 4 11 cML_refit40_93_v rIL_refit40_93_v 135 26 66 94493 686993 = (239262, 3801230) := by decide +kernel
private theorem refit40_93_v_2 : pluckerChunk 74 22 22 8 96 4 11 cML_refit40_93_v rIL_refit40_93_v 135 26 40 239262 3801230 = (293190, 6246025) := by decide +kernel
private theorem refit40_93_v_3 : pluckerChunk 74 22 22 8 96 4 11 cML_refit40_93_v rIL_refit40_93_v 135 26 14 293190 6246025 = (294476, 6329942) := by decide +kernel
private theorem refit40_93_v_4 : pluckerChunk 74 22 22 8 96 4 11 cML_refit40_93_v rIL_refit40_93_v 135 14 0 294476 6329942 = (294476, 6329942) := by decide +kernel
private theorem refit40_93_v : pluckerUGFast 74 22 22 8 96 4 = (294476, 6329942) := by
  apply pluckerUGFast_of_chunk cMF_refit40_93_v root_refit40_93_v cm_refit40_93_v rl_refit40_93_v
  rw [show 22 + 96 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, refit40_93_v_0]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, refit40_93_v_1]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refit40_93_v_2]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refit40_93_v_3]
  exact refit40_93_v_4
private def cML_refit40_93_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_refit40_93_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_refit40_93_u : cFastB 22 22 8 96 22 22 = 135 := by decide +kernel
private theorem root_refit40_93_u : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_refit40_93_u : buildCMid 22 22 8 96 (nmin (74 + 1) 22) 0 = cML_refit40_93_u := by decide +kernel
private theorem rl_refit40_93_u : buildRInf 2 135 200 1 = rIL_refit40_93_u := by decide +kernel
private theorem refit40_93_u_0 : pluckerChunk 74 22 22 8 96 2 11 cML_refit40_93_u rIL_refit40_93_u 135 26 92 0 0 = (97838, 508054) := by decide +kernel
private theorem refit40_93_u_1 : pluckerChunk 74 22 22 8 96 2 11 cML_refit40_93_u rIL_refit40_93_u 135 26 66 97838 508054 = (254386, 3366968) := by decide +kernel
private theorem refit40_93_u_2 : pluckerChunk 74 22 22 8 96 2 11 cML_refit40_93_u rIL_refit40_93_u 135 26 40 254386 3366968 = (320463, 6159209) := by decide +kernel
private theorem refit40_93_u_3 : pluckerChunk 74 22 22 8 96 2 11 cML_refit40_93_u rIL_refit40_93_u 135 26 14 320463 6159209 = (324250, 6393766) := by decide +kernel
private theorem refit40_93_u_4 : pluckerChunk 74 22 22 8 96 2 11 cML_refit40_93_u rIL_refit40_93_u 135 14 0 324250 6393766 = (324250, 6393766) := by decide +kernel
private theorem refit40_93_u : pluckerUGFast 74 22 22 8 96 2 = (324250, 6393766) := by
  apply pluckerUGFast_of_chunk cMF_refit40_93_u root_refit40_93_u cm_refit40_93_u rl_refit40_93_u
  rw [show 22 + 96 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, refit40_93_u_0]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, refit40_93_u_1]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refit40_93_u_2]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refit40_93_u_3]
  exact refit40_93_u_4
theorem refit40_93_checked3101_3200 : proved 3101 3200 refit40_93 := by
  change skewCheck 3101 3200 212 2 ⟨54,74,22,22,8,4,71⟩ = true
  exact skewCheck_of_vals refit40_93_stats refit40_93_rank refit40_93_u refit40_93_v (by decide +kernel)

def refit40_94 : Device := ⟨⟨50,68,20,20,7,2,62⟩, 212, 2⟩
private theorem refit40_94_stats : triStatsFast 68 20 20 7 = (6608, 256508, 81844) := by decide +kernel
private theorem refit40_94_rank_0 : triRankChunk 50 20 20 7 69 0 0 = 98699 := by decide +kernel
private theorem refit40_94_rank : triRankFastB 50 68 20 20 7 = 98699 := by
  apply triRankFastB_of_chunk
  exact refit40_94_rank_0
private def cML_refit40_94_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refit40_94_v : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem cMF_refit40_94_v : cFastB 20 20 7 88 20 20 = 112 := by decide +kernel
private theorem root_refit40_94_v : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refit40_94_v : buildCMid 20 20 7 88 (nmin (68 + 1) 20) 0 = cML_refit40_94_v := by decide +kernel
private theorem rl_refit40_94_v : buildRInf 2 112 200 1 = rIL_refit40_94_v := by decide +kernel
private theorem refit40_94_v_0 : pluckerChunk 68 20 20 7 88 2 10 cML_refit40_94_v rIL_refit40_94_v 112 26 82 0 0 = (81718, 452684) := by decide +kernel
private theorem refit40_94_v_1 : pluckerChunk 68 20 20 7 88 2 10 cML_refit40_94_v rIL_refit40_94_v 112 26 56 81718 452684 = (190822, 2646261) := by decide +kernel
private theorem refit40_94_v_2 : pluckerChunk 68 20 20 7 88 2 10 cML_refit40_94_v rIL_refit40_94_v 112 26 30 190822 2646261 = (225354, 4135402) := by decide +kernel
private theorem refit40_94_v_3 : pluckerChunk 68 20 20 7 88 2 10 cML_refit40_94_v rIL_refit40_94_v 112 26 4 225354 4135402 = (225563, 4148580) := by decide +kernel
private theorem refit40_94_v_4 : pluckerChunk 68 20 20 7 88 2 10 cML_refit40_94_v rIL_refit40_94_v 112 4 0 225563 4148580 = (225563, 4148580) := by decide +kernel
private theorem refit40_94_v : pluckerUGFast 68 20 20 7 88 2 = (225563, 4148580) := by
  apply pluckerUGFast_of_chunk cMF_refit40_94_v root_refit40_94_v cm_refit40_94_v rl_refit40_94_v
  rw [show 20 + 88 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, refit40_94_v_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, refit40_94_v_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, refit40_94_v_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, refit40_94_v_3]
  exact refit40_94_v_4
theorem refit40_94_checked3101_3200 : proved 3101 3200 refit40_94 := by
  change skewCheck 3101 3200 212 2 ⟨50,68,20,20,7,2,62⟩ = true
  exact skewCheck_of_vals refit40_94_stats refit40_94_rank refit40_94_v refit40_94_v (by decide +kernel)

def refit40_95 : Device := ⟨⟨46,63,18,18,6,2,80⟩, 212, 2⟩
private theorem refit40_95_stats : triStatsFast 63 18 18 6 = (5005, 179361, 55342) := by decide +kernel
private theorem refit40_95_rank_0 : triRankChunk 46 18 18 6 64 0 0 = 68600 := by decide +kernel
private theorem refit40_95_rank : triRankFastB 46 63 18 18 6 = 68600 := by
  apply triRankFastB_of_chunk
  exact refit40_95_rank_0
private def cML_refit40_95_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_refit40_95_v : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem cMF_refit40_95_v : cFastB 18 18 6 81 18 18 = 91 := by decide +kernel
private theorem root_refit40_95_v : Nat.sqrt 91 = 9 := by decide +kernel
private theorem cm_refit40_95_v : buildCMid 18 18 6 81 (nmin (63 + 1) 18) 0 = cML_refit40_95_v := by decide +kernel
private theorem rl_refit40_95_v : buildRInf 2 91 200 1 = rIL_refit40_95_v := by decide +kernel
private theorem refit40_95_v_0 : pluckerChunk 63 18 18 6 81 2 9 cML_refit40_95_v rIL_refit40_95_v 91 26 73 0 0 = (66667, 401577) := by decide +kernel
private theorem refit40_95_v_1 : pluckerChunk 63 18 18 6 81 2 9 cML_refit40_95_v rIL_refit40_95_v 91 26 47 66667 401577 = (140609, 2028440) := by decide +kernel
private theorem refit40_95_v_2 : pluckerChunk 63 18 18 6 81 2 9 cML_refit40_95_v rIL_refit40_95_v 91 26 21 140609 2028440 = (156440, 2717071) := by decide +kernel
private theorem refit40_95_v_3 : pluckerChunk 63 18 18 6 81 2 9 cML_refit40_95_v rIL_refit40_95_v 91 21 0 156440 2717071 = (156440, 2717071) := by decide +kernel
private theorem refit40_95_v : pluckerUGFast 63 18 18 6 81 2 = (156440, 2717071) := by
  apply pluckerUGFast_of_chunk cMF_refit40_95_v root_refit40_95_v cm_refit40_95_v rl_refit40_95_v
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, refit40_95_v_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, refit40_95_v_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, refit40_95_v_2]
  exact refit40_95_v_3
theorem refit40_95_checked3101_3200 : proved 3101 3200 refit40_95 := by
  change skewCheck 3101 3200 212 2 ⟨46,63,18,18,6,2,80⟩ = true
  exact skewCheck_of_vals refit40_95_stats refit40_95_rank refit40_95_v refit40_95_v (by decide +kernel)

def refit40_96 : Device := ⟨⟨38,52,15,15,6,1,71⟩, 70, 0⟩
private theorem refit40_96_stats : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel
private theorem refit40_96_rank_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
private theorem refit40_96_rank : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact refit40_96_rank_0
private def cML_refit40_96_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_refit40_96_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_refit40_96_v : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_refit40_96_v : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_refit40_96_v : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_refit40_96_v := by decide +kernel
private theorem rl_refit40_96_v : buildRInf 1 70 200 1 = rIL_refit40_96_v := by decide +kernel
private theorem refit40_96_v_0 : pluckerChunk 52 15 15 6 67 1 8 cML_refit40_96_v rIL_refit40_96_v 70 26 56 0 0 = (46278, 253471) := by decide +kernel
private theorem refit40_96_v_1 : pluckerChunk 52 15 15 6 67 1 8 cML_refit40_96_v rIL_refit40_96_v 70 26 30 46278 253471 = (84133, 1085146) := by decide +kernel
private theorem refit40_96_v_2 : pluckerChunk 52 15 15 6 67 1 8 cML_refit40_96_v rIL_refit40_96_v 70 26 4 84133 1085146 = (86716, 1191345) := by decide +kernel
private theorem refit40_96_v_3 : pluckerChunk 52 15 15 6 67 1 8 cML_refit40_96_v rIL_refit40_96_v 70 4 0 86716 1191345 = (86716, 1191345) := by decide +kernel
private theorem refit40_96_v : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := by
  apply pluckerUGFast_of_chunk cMF_refit40_96_v root_refit40_96_v cm_refit40_96_v rl_refit40_96_v
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, refit40_96_v_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, refit40_96_v_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, refit40_96_v_2]
  exact refit40_96_v_3
private def cML_refit40_96_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_refit40_96_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_refit40_96_u : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_refit40_96_u : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_refit40_96_u : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_refit40_96_u := by decide +kernel
private theorem rl_refit40_96_u : buildRInf 0 70 200 1 = rIL_refit40_96_u := by decide +kernel
private theorem refit40_96_u_0 : pluckerChunk 52 15 15 6 67 0 8 cML_refit40_96_u rIL_refit40_96_u 70 26 56 0 0 = (47930, 196465) := by decide +kernel
private theorem refit40_96_u_1 : pluckerChunk 52 15 15 6 67 0 8 cML_refit40_96_u rIL_refit40_96_u 70 26 30 47930 196465 = (90117, 1032963) := by decide +kernel
private theorem refit40_96_u_2 : pluckerChunk 52 15 15 6 67 0 8 cML_refit40_96_u rIL_refit40_96_u 70 26 4 90117 1032963 = (94281, 1196578) := by decide +kernel
private theorem refit40_96_u_3 : pluckerChunk 52 15 15 6 67 0 8 cML_refit40_96_u rIL_refit40_96_u 70 4 0 94281 1196578 = (94281, 1196578) := by decide +kernel
private theorem refit40_96_u : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := by
  apply pluckerUGFast_of_chunk cMF_refit40_96_u root_refit40_96_u cm_refit40_96_u rl_refit40_96_u
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, refit40_96_u_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, refit40_96_u_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, refit40_96_u_2]
  exact refit40_96_u_3
theorem refit40_96_checked3101_3200 : proved 3101 3200 refit40_96 := by
  change skewCheck 3101 3200 70 0 ⟨38,52,15,15,6,1,71⟩ = true
  exact skewCheck_of_vals refit40_96_stats refit40_96_rank refit40_96_u refit40_96_v (by decide +kernel)

def refit40_97 : Device := ⟨⟨38,52,15,15,5,1,92⟩, 70, 0⟩
private theorem refit40_97_stats : triStatsFast 52 15 15 5 = (3003, 88913, 27585) := by decide +kernel
private theorem refit40_97_rank_0 : triRankChunk 38 15 15 5 53 0 0 = 34116 := by decide +kernel
private theorem refit40_97_rank : triRankFastB 38 52 15 15 5 = 34116 := by
  apply triRankFastB_of_chunk
  exact refit40_97_rank_0
private def cML_refit40_97_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_refit40_97_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem cMF_refit40_97_v : cFastB 15 15 5 67 15 15 = 66 := by decide +kernel
private theorem root_refit40_97_v : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_refit40_97_v : buildCMid 15 15 5 67 (nmin (52 + 1) 15) 0 = cML_refit40_97_v := by decide +kernel
private theorem rl_refit40_97_v : buildRInf 1 66 200 1 = rIL_refit40_97_v := by decide +kernel
private theorem refit40_97_v_0 : pluckerChunk 52 15 15 5 67 1 8 cML_refit40_97_v rIL_refit40_97_v 66 26 56 0 0 = (44121, 247920) := by decide +kernel
private theorem refit40_97_v_1 : pluckerChunk 52 15 15 5 67 1 8 cML_refit40_97_v rIL_refit40_97_v 66 26 30 44121 247920 = (79299, 1031053) := by decide +kernel
private theorem refit40_97_v_2 : pluckerChunk 52 15 15 5 67 1 8 cML_refit40_97_v rIL_refit40_97_v 66 26 4 79299 1031053 = (81557, 1124599) := by decide +kernel
private theorem refit40_97_v_3 : pluckerChunk 52 15 15 5 67 1 8 cML_refit40_97_v rIL_refit40_97_v 66 4 0 81557 1124599 = (81557, 1124599) := by decide +kernel
private theorem refit40_97_v : pluckerUGFast 52 15 15 5 67 1 = (81557, 1124599) := by
  apply pluckerUGFast_of_chunk cMF_refit40_97_v root_refit40_97_v cm_refit40_97_v rl_refit40_97_v
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, refit40_97_v_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, refit40_97_v_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, refit40_97_v_2]
  exact refit40_97_v_3
private def cML_refit40_97_u : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_refit40_97_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_refit40_97_u : cFastB 15 15 5 67 15 15 = 66 := by decide +kernel
private theorem root_refit40_97_u : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_refit40_97_u : buildCMid 15 15 5 67 (nmin (52 + 1) 15) 0 = cML_refit40_97_u := by decide +kernel
private theorem rl_refit40_97_u : buildRInf 0 66 200 1 = rIL_refit40_97_u := by decide +kernel
private theorem refit40_97_u_0 : pluckerChunk 52 15 15 5 67 0 8 cML_refit40_97_u rIL_refit40_97_u 66 26 56 0 0 = (45707, 193583) := by decide +kernel
private theorem refit40_97_u_1 : pluckerChunk 52 15 15 5 67 0 8 cML_refit40_97_u rIL_refit40_97_u 66 26 30 45707 193583 = (84931, 983916) := by decide +kernel
private theorem refit40_97_u_2 : pluckerChunk 52 15 15 5 67 0 8 cML_refit40_97_u rIL_refit40_97_u 66 26 4 84931 983916 = (88615, 1129891) := by decide +kernel
private theorem refit40_97_u_3 : pluckerChunk 52 15 15 5 67 0 8 cML_refit40_97_u rIL_refit40_97_u 66 4 0 88615 1129891 = (88615, 1129891) := by decide +kernel
private theorem refit40_97_u : pluckerUGFast 52 15 15 5 67 0 = (88615, 1129891) := by
  apply pluckerUGFast_of_chunk cMF_refit40_97_u root_refit40_97_u cm_refit40_97_u rl_refit40_97_u
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, refit40_97_u_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, refit40_97_u_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, refit40_97_u_2]
  exact refit40_97_u_3
theorem refit40_97_checked3101_3200 : proved 3101 3200 refit40_97 := by
  change skewCheck 3101 3200 70 0 ⟨38,52,15,15,5,1,92⟩ = true
  exact skewCheck_of_vals refit40_97_stats refit40_97_rank refit40_97_u refit40_97_v (by decide +kernel)

def refit40_98 : Device := ⟨⟨36,49,14,14,5,1,102⟩, 70, 0⟩
private theorem refit40_98_stats : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem refit40_98_rank_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem refit40_98_rank : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact refit40_98_rank_0
private def cML_refit40_98_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_refit40_98_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem cMF_refit40_98_v : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_refit40_98_v : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_refit40_98_v : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_refit40_98_v := by decide +kernel
private theorem rl_refit40_98_v : buildRInf 1 60 200 1 = rIL_refit40_98_v := by decide +kernel
private theorem refit40_98_v_0 : pluckerChunk 49 14 14 5 63 1 7 cML_refit40_98_v rIL_refit40_98_v 60 26 51 0 0 = (38402, 225891) := by decide +kernel
private theorem refit40_98_v_1 : pluckerChunk 49 14 14 5 63 1 7 cML_refit40_98_v rIL_refit40_98_v 60 26 25 38402 225891 = (64963, 828344) := by decide +kernel
private theorem refit40_98_v_2 : pluckerChunk 49 14 14 5 63 1 7 cML_refit40_98_v rIL_refit40_98_v 60 25 0 64963 828344 = (65757, 861247) := by decide +kernel
private theorem refit40_98_v : pluckerUGFast 49 14 14 5 63 1 = (65757, 861247) := by
  apply pluckerUGFast_of_chunk cMF_refit40_98_v root_refit40_98_v cm_refit40_98_v rl_refit40_98_v
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, refit40_98_v_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, refit40_98_v_1]
  exact refit40_98_v_2
private def cML_refit40_98_u : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_refit40_98_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_refit40_98_u : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_refit40_98_u : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_refit40_98_u : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_refit40_98_u := by decide +kernel
private theorem rl_refit40_98_u : buildRInf 0 60 200 1 = rIL_refit40_98_u := by decide +kernel
private theorem refit40_98_u_0 : pluckerChunk 49 14 14 5 63 0 7 cML_refit40_98_u rIL_refit40_98_u 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem refit40_98_u_1 : pluckerChunk 49 14 14 5 63 0 7 cML_refit40_98_u rIL_refit40_98_u 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem refit40_98_u_2 : pluckerChunk 49 14 14 5 63 0 7 cML_refit40_98_u rIL_refit40_98_u 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem refit40_98_u : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_refit40_98_u root_refit40_98_u cm_refit40_98_u rl_refit40_98_u
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, refit40_98_u_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, refit40_98_u_1]
  exact refit40_98_u_2
theorem refit40_98_checked3101_3200 : proved 3101 3200 refit40_98 := by
  change skewCheck 3101 3200 70 0 ⟨36,49,14,14,5,1,102⟩ = true
  exact skewCheck_of_vals refit40_98_stats refit40_98_rank refit40_98_u refit40_98_v (by decide +kernel)


end Koala7039.Projection.Cases
