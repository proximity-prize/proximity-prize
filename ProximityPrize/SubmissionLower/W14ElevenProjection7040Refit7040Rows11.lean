import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows10
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refit40_71 : Device := ⟨⟨44,60,16,16,4,2,86⟩, 300, 0⟩
private theorem refit40_71_stats : triStatsFast 60 16 16 4 = (3445, 116610, 32350) := by decide +kernel
private theorem refit40_71_rank_0 : triRankChunk 44 16 16 4 61 0 0 = 46100 := by decide +kernel
private theorem refit40_71_rank : triRankFastB 44 60 16 16 4 = 46100 := by
  apply triRankFastB_of_chunk
  exact refit40_71_rank_0
private def cML_refit40_71_v : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 59, 62, 64]
private def rIL_refit40_71_v : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63]
private theorem cMF_refit40_71_v : cFastB 16 16 4 76 16 16 = 65 := by decide +kernel
private theorem root_refit40_71_v : Nat.sqrt 65 = 8 := by decide +kernel
private theorem cm_refit40_71_v : buildCMid 16 16 4 76 (nmin (60 + 1) 16) 0 = cML_refit40_71_v := by decide +kernel
private theorem rl_refit40_71_v : buildRInf 2 65 200 1 = rIL_refit40_71_v := by decide +kernel
private theorem refit40_71_v_0 : pluckerChunk 60 16 16 4 76 2 8 cML_refit40_71_v rIL_refit40_71_v 65 26 66 0 0 = (49699, 343204) := by decide +kernel
private theorem refit40_71_v_1 : pluckerChunk 60 16 16 4 76 2 8 cML_refit40_71_v rIL_refit40_71_v 65 26 40 49699 343204 = (94510, 1440118) := by decide +kernel
private theorem refit40_71_v_2 : pluckerChunk 60 16 16 4 76 2 8 cML_refit40_71_v rIL_refit40_71_v 65 26 14 94510 1440118 = (100759, 1720463) := by decide +kernel
private theorem refit40_71_v_3 : pluckerChunk 60 16 16 4 76 2 8 cML_refit40_71_v rIL_refit40_71_v 65 14 0 100759 1720463 = (100759, 1720463) := by decide +kernel
private theorem refit40_71_v : pluckerUGFast 60 16 16 4 76 2 = (100759, 1720463) := by
  apply pluckerUGFast_of_chunk cMF_refit40_71_v root_refit40_71_v cm_refit40_71_v rl_refit40_71_v
  rw [show 16 + 76 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, refit40_71_v_0]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refit40_71_v_1]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refit40_71_v_2]
  exact refit40_71_v_3
private def cML_refit40_71_u : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 59, 62, 64]
private def rIL_refit40_71_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_refit40_71_u : cFastB 16 16 4 76 16 16 = 65 := by decide +kernel
private theorem root_refit40_71_u : Nat.sqrt 65 = 8 := by decide +kernel
private theorem cm_refit40_71_u : buildCMid 16 16 4 76 (nmin (60 + 1) 16) 0 = cML_refit40_71_u := by decide +kernel
private theorem rl_refit40_71_u : buildRInf 0 65 200 1 = rIL_refit40_71_u := by decide +kernel
private theorem refit40_71_u_0 : pluckerChunk 60 16 16 4 76 0 8 cML_refit40_71_u rIL_refit40_71_u 65 26 66 0 0 = (52562, 225810) := by decide +kernel
private theorem refit40_71_u_1 : pluckerChunk 60 16 16 4 76 0 8 cML_refit40_71_u rIL_refit40_71_u 65 26 40 52562 225810 = (104556, 1288580) := by decide +kernel
private theorem refit40_71_u_2 : pluckerChunk 60 16 16 4 76 0 8 cML_refit40_71_u rIL_refit40_71_u 65 26 14 104556 1288580 = (115284, 1736360) := by decide +kernel
private theorem refit40_71_u_3 : pluckerChunk 60 16 16 4 76 0 8 cML_refit40_71_u rIL_refit40_71_u 65 14 0 115284 1736360 = (115284, 1736360) := by decide +kernel
private theorem refit40_71_u : pluckerUGFast 60 16 16 4 76 0 = (115284, 1736360) := by
  apply pluckerUGFast_of_chunk cMF_refit40_71_u root_refit40_71_u cm_refit40_71_u rl_refit40_71_u
  rw [show 16 + 76 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, refit40_71_u_0]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refit40_71_u_1]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refit40_71_u_2]
  exact refit40_71_u_3
theorem refit40_71_checked3101_3200 : proved 3101 3200 refit40_71 := by
  change skewCheck 3101 3200 300 0 ⟨44,60,16,16,4,2,86⟩ = true
  exact skewCheck_of_vals refit40_71_stats refit40_71_rank refit40_71_u refit40_71_v (by decide +kernel)

def refit40_72 : Device := ⟨⟨31,42,12,12,5,1,91⟩, 155, 0⟩
private theorem refit40_72_stats : triStatsFast 42 12 12 5 = (1776, 42428, 13409) := by decide +kernel
private theorem refit40_72_rank_0 : triRankChunk 31 12 12 5 43 0 0 = 16755 := by decide +kernel
private theorem refit40_72_rank : triRankFastB 31 42 12 12 5 = 16755 := by
  apply triRankFastB_of_chunk
  exact refit40_72_rank_0
private def cML_refit40_72_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_refit40_72_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46]
private theorem cMF_refit40_72_v : cFastB 12 12 5 54 12 12 = 48 := by decide +kernel
private theorem root_refit40_72_v : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_refit40_72_v : buildCMid 12 12 5 54 (nmin (42 + 1) 12) 0 = cML_refit40_72_v := by decide +kernel
private theorem rl_refit40_72_v : buildRInf 1 48 200 1 = rIL_refit40_72_v := by decide +kernel
private theorem refit40_72_v_0 : pluckerChunk 42 12 12 5 54 1 6 cML_refit40_72_v rIL_refit40_72_v 48 26 40 0 0 = (26599, 172373) := by decide +kernel
private theorem refit40_72_v_1 : pluckerChunk 42 12 12 5 54 1 6 cML_refit40_72_v rIL_refit40_72_v 48 26 14 26599 172373 = (38416, 438945) := by decide +kernel
private theorem refit40_72_v_2 : pluckerChunk 42 12 12 5 54 1 6 cML_refit40_72_v rIL_refit40_72_v 48 14 0 38416 438945 = (38416, 438945) := by decide +kernel
private theorem refit40_72_v : pluckerUGFast 42 12 12 5 54 1 = (38416, 438945) := by
  apply pluckerUGFast_of_chunk cMF_refit40_72_v root_refit40_72_v cm_refit40_72_v rl_refit40_72_v
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refit40_72_v_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refit40_72_v_1]
  exact refit40_72_v_2
private def cML_refit40_72_u : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_refit40_72_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_refit40_72_u : cFastB 12 12 5 54 12 12 = 48 := by decide +kernel
private theorem root_refit40_72_u : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_refit40_72_u : buildCMid 12 12 5 54 (nmin (42 + 1) 12) 0 = cML_refit40_72_u := by decide +kernel
private theorem rl_refit40_72_u : buildRInf 0 48 200 1 = rIL_refit40_72_u := by decide +kernel
private theorem refit40_72_u_0 : pluckerChunk 42 12 12 5 54 0 6 cML_refit40_72_u rIL_refit40_72_u 48 26 40 0 0 = (28043, 139483) := by decide +kernel
private theorem refit40_72_u_1 : pluckerChunk 42 12 12 5 54 0 6 cML_refit40_72_u rIL_refit40_72_u 48 26 14 28043 139483 = (42404, 440623) := by decide +kernel
private theorem refit40_72_u_2 : pluckerChunk 42 12 12 5 54 0 6 cML_refit40_72_u rIL_refit40_72_u 48 14 0 42404 440623 = (42428, 441579) := by decide +kernel
private theorem refit40_72_u : pluckerUGFast 42 12 12 5 54 0 = (42428, 441579) := by
  apply pluckerUGFast_of_chunk cMF_refit40_72_u root_refit40_72_u cm_refit40_72_u rl_refit40_72_u
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refit40_72_u_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refit40_72_u_1]
  exact refit40_72_u_2
theorem refit40_72_checked3101_3200 : proved 3101 3200 refit40_72 := by
  change skewCheck 3101 3200 155 0 ⟨31,42,12,12,5,1,91⟩ = true
  exact skewCheck_of_vals refit40_72_stats refit40_72_rank refit40_72_u refit40_72_v (by decide +kernel)

def refit40_73 : Device := ⟨⟨40,55,15,15,5,1,46⟩, 300, 0⟩
private theorem refit40_73_stats : triStatsFast 55 15 15 5 = (3201, 99605, 29460) := by decide +kernel
private theorem refit40_73_rank_0 : triRankChunk 40 15 15 5 56 0 0 = 38340 := by decide +kernel
private theorem refit40_73_rank : triRankFastB 40 55 15 15 5 = 38340 := by
  apply triRankFastB_of_chunk
  exact refit40_73_rank_0
private def cML_refit40_73_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_refit40_73_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem cMF_refit40_73_v : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem root_refit40_73_v : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_refit40_73_v : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_refit40_73_v := by decide +kernel
private theorem rl_refit40_73_v : buildRInf 1 66 200 1 = rIL_refit40_73_v := by decide +kernel
private theorem refit40_73_v_0 : pluckerChunk 55 15 15 5 70 1 8 cML_refit40_73_v rIL_refit40_73_v 66 26 59 0 0 = (47394, 267036) := by decide +kernel
private theorem refit40_73_v_1 : pluckerChunk 55 15 15 5 70 1 8 cML_refit40_73_v rIL_refit40_73_v 66 26 33 47394 267036 = (87720, 1178869) := by decide +kernel
private theorem refit40_73_v_2 : pluckerChunk 55 15 15 5 70 1 8 cML_refit40_73_v rIL_refit40_73_v 66 26 7 87720 1178869 = (91760, 1349470) := by decide +kernel
private theorem refit40_73_v_3 : pluckerChunk 55 15 15 5 70 1 8 cML_refit40_73_v rIL_refit40_73_v 66 7 0 91760 1349470 = (91760, 1349470) := by decide +kernel
private theorem refit40_73_v : pluckerUGFast 55 15 15 5 70 1 = (91760, 1349470) := by
  apply pluckerUGFast_of_chunk cMF_refit40_73_v root_refit40_73_v cm_refit40_73_v rl_refit40_73_v
  rw [show 15 + 70 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, refit40_73_v_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, refit40_73_v_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, refit40_73_v_2]
  exact refit40_73_v_3
private def cML_refit40_73_u : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_refit40_73_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_refit40_73_u : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem root_refit40_73_u : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_refit40_73_u : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_refit40_73_u := by decide +kernel
private theorem rl_refit40_73_u : buildRInf 0 66 200 1 = rIL_refit40_73_u := by decide +kernel
private theorem refit40_73_u_0 : pluckerChunk 55 15 15 5 70 0 8 cML_refit40_73_u rIL_refit40_73_u 66 26 59 0 0 = (48980, 207941) := by decide +kernel
private theorem refit40_73_u_1 : pluckerChunk 55 15 15 5 70 0 8 cML_refit40_73_u rIL_refit40_73_u 66 26 33 48980 207941 = (93352, 1114836) := by decide +kernel
private theorem refit40_73_u_2 : pluckerChunk 55 15 15 5 70 0 8 cML_refit40_73_u rIL_refit40_73_u 66 26 7 93352 1114836 = (99286, 1355110) := by decide +kernel
private theorem refit40_73_u_3 : pluckerChunk 55 15 15 5 70 0 8 cML_refit40_73_u rIL_refit40_73_u 66 7 0 99286 1355110 = (99286, 1355110) := by decide +kernel
private theorem refit40_73_u : pluckerUGFast 55 15 15 5 70 0 = (99286, 1355110) := by
  apply pluckerUGFast_of_chunk cMF_refit40_73_u root_refit40_73_u cm_refit40_73_u rl_refit40_73_u
  rw [show 15 + 70 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, refit40_73_u_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, refit40_73_u_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, refit40_73_u_2]
  exact refit40_73_u_3
theorem refit40_73_checked3101_3200 : proved 3101 3200 refit40_73 := by
  change skewCheck 3101 3200 300 0 ⟨40,55,15,15,5,1,46⟩ = true
  exact skewCheck_of_vals refit40_73_stats refit40_73_rank refit40_73_u refit40_73_v (by decide +kernel)

def refit40_74 : Device := ⟨⟨40,55,15,15,5,6,202⟩, 300, 0⟩
private theorem refit40_74_stats : triStatsFast 55 15 15 5 = (3201, 99605, 29460) := by decide +kernel
private theorem refit40_74_rank_0 : triRankChunk 40 15 15 5 56 0 0 = 38340 := by decide +kernel
private theorem refit40_74_rank : triRankFastB 40 55 15 15 5 = 38340 := by
  apply triRankFastB_of_chunk
  exact refit40_74_rank_0
private def cML_refit40_74_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_refit40_74_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58]
private theorem cMF_refit40_74_v : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem root_refit40_74_v : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_refit40_74_v : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_refit40_74_v := by decide +kernel
private theorem rl_refit40_74_v : buildRInf 6 66 200 1 = rIL_refit40_74_v := by decide +kernel
private theorem refit40_74_v_0 : pluckerChunk 55 15 15 5 70 6 8 cML_refit40_74_v rIL_refit40_74_v 66 26 59 0 0 = (40908, 466676) := by decide +kernel
private theorem refit40_74_v_1 : pluckerChunk 55 15 15 5 70 6 8 cML_refit40_74_v rIL_refit40_74_v 66 26 33 40908 466676 = (68889, 1277391) := by decide +kernel
private theorem refit40_74_v_2 : pluckerChunk 55 15 15 5 70 6 8 cML_refit40_74_v rIL_refit40_74_v 66 26 7 68889 1277391 = (69413, 1302718) := by decide +kernel
private theorem refit40_74_v_3 : pluckerChunk 55 15 15 5 70 6 8 cML_refit40_74_v rIL_refit40_74_v 66 7 0 69413 1302718 = (69413, 1302718) := by decide +kernel
private theorem refit40_74_v : pluckerUGFast 55 15 15 5 70 6 = (69413, 1302718) := by
  apply pluckerUGFast_of_chunk cMF_refit40_74_v root_refit40_74_v cm_refit40_74_v rl_refit40_74_v
  rw [show 15 + 70 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, refit40_74_v_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, refit40_74_v_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, refit40_74_v_2]
  exact refit40_74_v_3
private def cML_refit40_74_u : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_refit40_74_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_refit40_74_u : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem root_refit40_74_u : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_refit40_74_u : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_refit40_74_u := by decide +kernel
private theorem rl_refit40_74_u : buildRInf 0 66 200 1 = rIL_refit40_74_u := by decide +kernel
private theorem refit40_74_u_0 : pluckerChunk 55 15 15 5 70 0 8 cML_refit40_74_u rIL_refit40_74_u 66 26 59 0 0 = (48980, 207941) := by decide +kernel
private theorem refit40_74_u_1 : pluckerChunk 55 15 15 5 70 0 8 cML_refit40_74_u rIL_refit40_74_u 66 26 33 48980 207941 = (93352, 1114836) := by decide +kernel
private theorem refit40_74_u_2 : pluckerChunk 55 15 15 5 70 0 8 cML_refit40_74_u rIL_refit40_74_u 66 26 7 93352 1114836 = (99286, 1355110) := by decide +kernel
private theorem refit40_74_u_3 : pluckerChunk 55 15 15 5 70 0 8 cML_refit40_74_u rIL_refit40_74_u 66 7 0 99286 1355110 = (99286, 1355110) := by decide +kernel
private theorem refit40_74_u : pluckerUGFast 55 15 15 5 70 0 = (99286, 1355110) := by
  apply pluckerUGFast_of_chunk cMF_refit40_74_u root_refit40_74_u cm_refit40_74_u rl_refit40_74_u
  rw [show 15 + 70 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, refit40_74_u_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, refit40_74_u_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, refit40_74_u_2]
  exact refit40_74_u_3
theorem refit40_74_checked3101_3200 : proved 3101 3200 refit40_74 := by
  change skewCheck 3101 3200 300 0 ⟨40,55,15,15,5,6,202⟩ = true
  exact skewCheck_of_vals refit40_74_stats refit40_74_rank refit40_74_u refit40_74_v (by decide +kernel)

def refit40_75 : Device := ⟨⟨70,96,28,28,11,19,261⟩, 182, 2⟩
private theorem refit40_75_stats : triStatsFast 96 28 28 11 = (17928, 981846, 317470) := by decide +kernel
private theorem refit40_75_rank_0 : triRankChunk 70 28 28 11 70 27 0 = 224500 := by decide +kernel
private theorem refit40_75_rank_1 : triRankChunk 70 28 28 11 27 0 224500 = 369137 := by decide +kernel
private theorem refit40_75_rank : triRankFastB 70 96 28 28 11 = 369137 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, refit40_75_rank_0]
  exact refit40_75_rank_1
private def cML_refit40_75_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_refit40_75_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem cMF_refit40_75_v : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_refit40_75_v : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_refit40_75_v : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_refit40_75_v := by decide +kernel
private theorem rl_refit40_75_v : buildRInf 19 216 200 1 = rIL_refit40_75_v := by decide +kernel
private theorem refit40_75_v_0 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_75_v rIL_refit40_75_v 216 26 126 0 0 = (113683, 2485907) := by decide +kernel
private theorem refit40_75_v_1 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_75_v rIL_refit40_75_v 216 26 100 113683 2485907 = (388185, 11538697) := by decide +kernel
private theorem refit40_75_v_2 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_75_v rIL_refit40_75_v 216 26 74 388185 11538697 = (519017, 19097448) := by decide +kernel
private theorem refit40_75_v_3 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_75_v rIL_refit40_75_v 216 26 48 519017 19097448 = (532173, 20133206) := by decide +kernel
private theorem refit40_75_v_4 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_75_v rIL_refit40_75_v 216 26 22 532173 20133206 = (532173, 20133206) := by decide +kernel
private theorem refit40_75_v_5 : pluckerChunk 96 28 28 11 124 19 14 cML_refit40_75_v rIL_refit40_75_v 216 22 0 532173 20133206 = (532173, 20133206) := by decide +kernel
private theorem refit40_75_v : pluckerUGFast 96 28 28 11 124 19 = (532173, 20133206) := by
  apply pluckerUGFast_of_chunk cMF_refit40_75_v root_refit40_75_v cm_refit40_75_v rl_refit40_75_v
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, refit40_75_v_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, refit40_75_v_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, refit40_75_v_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, refit40_75_v_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, refit40_75_v_4]
  exact refit40_75_v_5
private def cML_refit40_75_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_refit40_75_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201]
private theorem cMF_refit40_75_u : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_refit40_75_u : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_refit40_75_u : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_refit40_75_u := by decide +kernel
private theorem rl_refit40_75_u : buildRInf 2 216 200 1 = rIL_refit40_75_u := by decide +kernel
private theorem refit40_75_u_0 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_75_u rIL_refit40_75_u 216 26 126 0 0 = (143029, 694536) := by decide +kernel
private theorem refit40_75_u_1 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_75_u rIL_refit40_75_u 216 26 100 143029 694536 = (528909, 5879235) := by decide +kernel
private theorem refit40_75_u_2 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_75_u rIL_refit40_75_u 216 26 74 528909 5879235 = (779783, 15172831) := by decide +kernel
private theorem refit40_75_u_3 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_75_u rIL_refit40_75_u 216 26 48 779783 15172831 = (885140, 21634092) := by decide +kernel
private theorem refit40_75_u_4 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_75_u rIL_refit40_75_u 216 26 22 885140 21634092 = (892504, 22233999) := by decide +kernel
private theorem refit40_75_u_5 : pluckerChunk 96 28 28 11 124 2 14 cML_refit40_75_u rIL_refit40_75_u 216 22 0 892504 22233999 = (892504, 22233999) := by decide +kernel
private theorem refit40_75_u : pluckerUGFast 96 28 28 11 124 2 = (892504, 22233999) := by
  apply pluckerUGFast_of_chunk cMF_refit40_75_u root_refit40_75_u cm_refit40_75_u rl_refit40_75_u
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, refit40_75_u_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, refit40_75_u_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, refit40_75_u_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, refit40_75_u_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, refit40_75_u_4]
  exact refit40_75_u_5
theorem refit40_75_checked3101_3200 : proved 3101 3200 refit40_75 := by
  change skewCheck 3101 3200 182 2 ⟨70,96,28,28,11,19,261⟩ = true
  exact skewCheck_of_vals refit40_75_stats refit40_75_rank refit40_75_u refit40_75_v (by decide +kernel)

def refit40_76 : Device := ⟨⟨140,191,59,59,26,30,123⟩, 487, 7⟩
private theorem refit40_76_stats : triStatsFast 191 59 59 26 = (149175, 16374519, 5663538) := by decide +kernel
private theorem refit40_76_rank_0 : triRankChunk 140 59 59 26 70 122 0 = 467568 := by decide +kernel
private theorem refit40_76_rank_1 : triRankChunk 140 59 59 26 70 52 467568 = 3942774 := by decide +kernel
private theorem refit40_76_rank_2 : triRankChunk 140 59 59 26 52 0 3942774 = 6082401 := by decide +kernel
private theorem refit40_76_rank : triRankFastB 140 191 59 59 26 = 6082401 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 70 + 122 by decide, triRankChunk_add, Nat.zero_add, refit40_76_rank_0]
  rw [show 122 = 70 + 52 by decide, triRankChunk_add, Nat.zero_add, refit40_76_rank_1]
  exact refit40_76_rank_2
private def cML_refit40_76_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_refit40_76_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814, 861, 909]
private theorem cMF_refit40_76_v : cFastB 59 59 26 250 59 59 = 918 := by decide +kernel
private theorem root_refit40_76_v : Nat.sqrt 918 = 30 := by decide +kernel
private theorem cm_refit40_76_v : buildCMid 59 59 26 250 (nmin (191 + 1) 59) 0 = cML_refit40_76_v := by decide +kernel
private theorem rl_refit40_76_v : buildRInf 30 918 200 1 = rIL_refit40_76_v := by decide +kernel
private theorem refit40_76_v_0 : pluckerChunk 191 59 59 26 250 30 30 cML_refit40_76_v rIL_refit40_76_v 918 26 283 0 0 = (259126, 8507750) := by decide +kernel
private theorem refit40_76_v_1 : pluckerChunk 191 59 59 26 250 30 30 cML_refit40_76_v rIL_refit40_76_v 918 26 257 259126 8507750 = (1759482, 61669995) := by decide +kernel
private theorem refit40_76_v_2 : pluckerChunk 191 59 59 26 250 30 30 cML_refit40_76_v rIL_refit40_76_v 918 26 231 1759482 61669995 = (4503371, 183044186) := by decide +kernel
private theorem refit40_76_v_3 : pluckerChunk 191 59 59 26 250 30 30 cML_refit40_76_v rIL_refit40_76_v 918 26 205 4503371 183044186 = (6731103, 336834173) := by decide +kernel
private theorem refit40_76_v_4 : pluckerChunk 191 59 59 26 250 30 30 cML_refit40_76_v rIL_refit40_76_v 918 26 179 6731103 336834173 = (8338267, 489489156) := by decide +kernel
private theorem refit40_76_v_5 : pluckerChunk 191 59 59 26 250 30 30 cML_refit40_76_v rIL_refit40_76_v 918 26 153 8338267 489489156 = (9324863, 608739599) := by decide +kernel
private theorem refit40_76_v_6 : pluckerChunk 191 59 59 26 250 30 30 cML_refit40_76_v rIL_refit40_76_v 918 26 127 9324863 608739599 = (9703046, 664106146) := by decide +kernel
private theorem refit40_76_v_7 : pluckerChunk 191 59 59 26 250 30 30 cML_refit40_76_v rIL_refit40_76_v 918 26 101 9703046 664106146 = (9724717, 667810441) := by decide +kernel
private theorem refit40_76_v_8 : pluckerChunk 191 59 59 26 250 30 30 cML_refit40_76_v rIL_refit40_76_v 918 26 75 9724717 667810441 = (9724717, 667810441) := by decide +kernel
private theorem refit40_76_v_9 : pluckerChunk 191 59 59 26 250 30 30 cML_refit40_76_v rIL_refit40_76_v 918 26 49 9724717 667810441 = (9724717, 667810441) := by decide +kernel
private theorem refit40_76_v_10 : pluckerChunk 191 59 59 26 250 30 30 cML_refit40_76_v rIL_refit40_76_v 918 26 23 9724717 667810441 = (9724717, 667810441) := by decide +kernel
private theorem refit40_76_v_11 : pluckerChunk 191 59 59 26 250 30 30 cML_refit40_76_v rIL_refit40_76_v 918 23 0 9724717 667810441 = (9724717, 667810441) := by decide +kernel
private theorem refit40_76_v : pluckerUGFast 191 59 59 26 250 30 = (9724717, 667810441) := by
  apply pluckerUGFast_of_chunk cMF_refit40_76_v root_refit40_76_v cm_refit40_76_v rl_refit40_76_v
  rw [show 59 + 250 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_v_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_v_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_v_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_v_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_v_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_v_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_v_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_v_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_v_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_v_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_v_10]
  exact refit40_76_v_11
private def cML_refit40_76_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_refit40_76_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908]
private theorem cMF_refit40_76_u : cFastB 59 59 26 250 59 59 = 918 := by decide +kernel
private theorem root_refit40_76_u : Nat.sqrt 918 = 30 := by decide +kernel
private theorem cm_refit40_76_u : buildCMid 59 59 26 250 (nmin (191 + 1) 59) 0 = cML_refit40_76_u := by decide +kernel
private theorem rl_refit40_76_u : buildRInf 7 918 200 1 = rIL_refit40_76_u := by decide +kernel
private theorem refit40_76_u_0 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_76_u rIL_refit40_76_u 918 26 283 0 0 = (298893, 2938116) := by decide +kernel
private theorem refit40_76_u_1 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_76_u rIL_refit40_76_u 918 26 257 298893 2938116 = (2052801, 24712836) := by decide +kernel
private theorem refit40_76_u_2 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_76_u rIL_refit40_76_u 918 26 231 2052801 24712836 = (5381714, 87966648) := by decide +kernel
private theorem refit40_76_u_3 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_76_u rIL_refit40_76_u 918 26 205 5381714 87966648 = (8308838, 203557092) := by decide +kernel
private theorem refit40_76_u_4 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_76_u rIL_refit40_76_u 918 26 179 8308838 203557092 = (10622448, 353957849) := by decide +kernel
private theorem refit40_76_u_5 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_76_u rIL_refit40_76_u 918 26 153 10622448 353957849 = (12315490, 507689258) := by decide +kernel
private theorem refit40_76_u_6 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_76_u rIL_refit40_76_u 918 26 127 12315490 507689258 = (13387964, 632481783) := by decide +kernel
private theorem refit40_76_u_7 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_76_u rIL_refit40_76_u 918 26 101 13387964 632481783 = (13857546, 698758547) := by decide +kernel
private theorem refit40_76_u_8 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_76_u rIL_refit40_76_u 918 26 75 13857546 698758547 = (13926060, 710008170) := by decide +kernel
private theorem refit40_76_u_9 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_76_u rIL_refit40_76_u 918 26 49 13926060 710008170 = (13926060, 710008170) := by decide +kernel
private theorem refit40_76_u_10 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_76_u rIL_refit40_76_u 918 26 23 13926060 710008170 = (13926060, 710008170) := by decide +kernel
private theorem refit40_76_u_11 : pluckerChunk 191 59 59 26 250 7 30 cML_refit40_76_u rIL_refit40_76_u 918 23 0 13926060 710008170 = (13926060, 710008170) := by decide +kernel
private theorem refit40_76_u : pluckerUGFast 191 59 59 26 250 7 = (13926060, 710008170) := by
  apply pluckerUGFast_of_chunk cMF_refit40_76_u root_refit40_76_u cm_refit40_76_u rl_refit40_76_u
  rw [show 59 + 250 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_u_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_u_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_u_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_u_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_u_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_u_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_u_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_u_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_u_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_u_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, refit40_76_u_10]
  exact refit40_76_u_11
theorem refit40_76_checked3101_3200 : proved 3101 3200 refit40_76 := by
  change skewCheck 3101 3200 487 7 ⟨140,191,59,59,26,30,123⟩ = true
  exact skewCheck_of_vals refit40_76_stats refit40_76_rank refit40_76_u refit40_76_v (by decide +kernel)

def refit40_77 : Device := ⟨⟨114,156,47,47,20,23,118⟩, 487, 7⟩
private theorem refit40_77_stats : triStatsFast 156 47 47 20 = (78498, 7015232, 2364166) := by decide +kernel
private theorem refit40_77_rank_0 : triRankChunk 114 47 47 20 70 87 0 = 366121 := by decide +kernel
private theorem refit40_77_rank_1 : triRankChunk 114 47 47 20 70 17 366121 = 2512449 := by decide +kernel
private theorem refit40_77_rank_2 : triRankChunk 114 47 47 20 17 0 2512449 = 2611287 := by decide +kernel
private theorem refit40_77_rank : triRankFastB 114 156 47 47 20 = 2611287 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 70 + 87 by decide, triRankChunk_add, Nat.zero_add, refit40_77_rank_0]
  rw [show 87 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, refit40_77_rank_1]
  exact refit40_77_rank_2
private def cML_refit40_77_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_refit40_77_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578]
private theorem cMF_refit40_77_v : cFastB 47 47 20 203 47 47 = 588 := by decide +kernel
private theorem root_refit40_77_v : Nat.sqrt 588 = 24 := by decide +kernel
private theorem cm_refit40_77_v : buildCMid 47 47 20 203 (nmin (156 + 1) 47) 0 = cML_refit40_77_v := by decide +kernel
private theorem rl_refit40_77_v : buildRInf 23 588 200 1 = rIL_refit40_77_v := by decide +kernel
private theorem refit40_77_v_0 : pluckerChunk 156 47 47 20 203 23 24 cML_refit40_77_v rIL_refit40_77_v 588 26 224 0 0 = (210714, 5444172) := by decide +kernel
private theorem refit40_77_v_1 : pluckerChunk 156 47 47 20 203 23 24 cML_refit40_77_v rIL_refit40_77_v 588 26 198 210714 5444172 = (1364436, 38898937) := by decide +kernel
private theorem refit40_77_v_2 : pluckerChunk 156 47 47 20 203 23 24 cML_refit40_77_v rIL_refit40_77_v 588 26 172 1364436 38898937 = (2689738, 100517317) := by decide +kernel
private theorem refit40_77_v_3 : pluckerChunk 156 47 47 20 203 23 24 cML_refit40_77_v rIL_refit40_77_v 588 26 146 2689738 100517317 = (3617548, 167652151) := by decide +kernel
private theorem refit40_77_v_4 : pluckerChunk 156 47 47 20 203 23 24 cML_refit40_77_v rIL_refit40_77_v 588 26 120 3617548 167652151 = (4147870, 219633768) := by decide +kernel
private theorem refit40_77_v_5 : pluckerChunk 156 47 47 20 203 23 24 cML_refit40_77_v rIL_refit40_77_v 588 26 94 4147870 219633768 = (4298194, 238026270) := by decide +kernel
private theorem refit40_77_v_6 : pluckerChunk 156 47 47 20 203 23 24 cML_refit40_77_v rIL_refit40_77_v 588 26 68 4298194 238026270 = (4299080, 238157169) := by decide +kernel
private theorem refit40_77_v_7 : pluckerChunk 156 47 47 20 203 23 24 cML_refit40_77_v rIL_refit40_77_v 588 26 42 4299080 238157169 = (4299080, 238157169) := by decide +kernel
private theorem refit40_77_v_8 : pluckerChunk 156 47 47 20 203 23 24 cML_refit40_77_v rIL_refit40_77_v 588 26 16 4299080 238157169 = (4299080, 238157169) := by decide +kernel
private theorem refit40_77_v_9 : pluckerChunk 156 47 47 20 203 23 24 cML_refit40_77_v rIL_refit40_77_v 588 16 0 4299080 238157169 = (4299080, 238157169) := by decide +kernel
private theorem refit40_77_v : pluckerUGFast 156 47 47 20 203 23 = (4299080, 238157169) := by
  apply pluckerUGFast_of_chunk cMF_refit40_77_v root_refit40_77_v cm_refit40_77_v rl_refit40_77_v
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, refit40_77_v_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, refit40_77_v_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, refit40_77_v_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, refit40_77_v_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, refit40_77_v_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, refit40_77_v_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, refit40_77_v_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, refit40_77_v_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, refit40_77_v_8]
  exact refit40_77_v_9
private def cML_refit40_77_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_refit40_77_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566]
private theorem cMF_refit40_77_u : cFastB 47 47 20 203 47 47 = 588 := by decide +kernel
private theorem root_refit40_77_u : Nat.sqrt 588 = 24 := by decide +kernel
private theorem cm_refit40_77_u : buildCMid 47 47 20 203 (nmin (156 + 1) 47) 0 = cML_refit40_77_u := by decide +kernel
private theorem rl_refit40_77_u : buildRInf 7 588 200 1 = rIL_refit40_77_u := by decide +kernel
private theorem refit40_77_u_0 : pluckerChunk 156 47 47 20 203 7 24 cML_refit40_77_u rIL_refit40_77_u 588 26 224 0 0 = (238378, 2344236) := by decide +kernel
private theorem refit40_77_u_1 : pluckerChunk 156 47 47 20 203 7 24 cML_refit40_77_u rIL_refit40_77_u 588 26 198 238378 2344236 = (1565221, 19320358) := by decide +kernel
private theorem refit40_77_u_2 : pluckerChunk 156 47 47 20 203 7 24 cML_refit40_77_u rIL_refit40_77_u 588 26 172 1565221 19320358 = (3186886, 63267657) := by decide +kernel
private theorem refit40_77_u_3 : pluckerChunk 156 47 47 20 203 7 24 cML_refit40_77_u rIL_refit40_77_u 588 26 146 3186886 63267657 = (4421028, 127643683) := by decide +kernel
private theorem refit40_77_u_4 : pluckerChunk 156 47 47 20 203 7 24 cML_refit40_77_u rIL_refit40_77_u 588 26 120 4421028 127643683 = (5257682, 192795757) := by decide +kernel
private theorem refit40_77_u_5 : pluckerChunk 156 47 47 20 203 7 24 cML_refit40_77_u rIL_refit40_77_u 588 26 94 5257682 192795757 = (5696998, 238071741) := by decide +kernel
private theorem refit40_77_u_6 : pluckerChunk 156 47 47 20 203 7 24 cML_refit40_77_u rIL_refit40_77_u 588 26 68 5696998 238071741 = (5795096, 250463890) := by decide +kernel
private theorem refit40_77_u_7 : pluckerChunk 156 47 47 20 203 7 24 cML_refit40_77_u rIL_refit40_77_u 588 26 42 5795096 250463890 = (5795328, 250498830) := by decide +kernel
private theorem refit40_77_u_8 : pluckerChunk 156 47 47 20 203 7 24 cML_refit40_77_u rIL_refit40_77_u 588 26 16 5795328 250498830 = (5795328, 250498830) := by decide +kernel
private theorem refit40_77_u_9 : pluckerChunk 156 47 47 20 203 7 24 cML_refit40_77_u rIL_refit40_77_u 588 16 0 5795328 250498830 = (5795328, 250498830) := by decide +kernel
private theorem refit40_77_u : pluckerUGFast 156 47 47 20 203 7 = (5795328, 250498830) := by
  apply pluckerUGFast_of_chunk cMF_refit40_77_u root_refit40_77_u cm_refit40_77_u rl_refit40_77_u
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, refit40_77_u_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, refit40_77_u_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, refit40_77_u_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, refit40_77_u_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, refit40_77_u_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, refit40_77_u_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, refit40_77_u_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, refit40_77_u_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, refit40_77_u_8]
  exact refit40_77_u_9
theorem refit40_77_checked3101_3200 : proved 3101 3200 refit40_77 := by
  change skewCheck 3101 3200 487 7 ⟨114,156,47,47,20,23,118⟩ = true
  exact skewCheck_of_vals refit40_77_stats refit40_77_rank refit40_77_u refit40_77_v (by decide +kernel)


end Koala7039.Projection.Cases
