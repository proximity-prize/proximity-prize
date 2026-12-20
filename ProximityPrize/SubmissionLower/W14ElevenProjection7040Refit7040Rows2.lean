import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows17
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refit40_8 : Device := ⟨⟨55,75,22,22,8,4,110⟩, 8500000, 7⟩
private theorem refit40_8_stats : triStatsFast 75 22 22 8 = (8775, 375615, 120405) := by decide +kernel
private theorem refit40_8_rank_0 : triRankChunk 55 22 22 8 70 6 0 = 140589 := by decide +kernel
private theorem refit40_8_rank_1 : triRankChunk 55 22 22 8 6 0 140589 = 143459 := by decide +kernel
private theorem refit40_8_rank : triRankFastB 55 75 22 22 8 = 143459 := by
  apply triRankFastB_of_chunk
  rw [show 75 + 1 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, refit40_8_rank_0]
  exact refit40_8_rank_1
private def cML_refit40_8_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_refit40_8_v : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126]
private theorem cMF_refit40_8_v : cFastB 22 22 8 97 22 22 = 135 := by decide +kernel
private theorem root_refit40_8_v : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_refit40_8_v : buildCMid 22 22 8 97 (nmin (75 + 1) 22) 0 = cML_refit40_8_v := by decide +kernel
private theorem rl_refit40_8_v : buildRInf 4 135 200 1 = rIL_refit40_8_v := by decide +kernel
private theorem refit40_8_v_0 : pluckerChunk 75 22 22 8 97 4 11 cML_refit40_8_v rIL_refit40_8_v 135 26 93 0 0 = (96098, 698640) := by decide +kernel
private theorem refit40_8_v_1 : pluckerChunk 75 22 22 8 97 4 11 cML_refit40_8_v rIL_refit40_8_v 135 26 67 96098 698640 = (244377, 3892748) := by decide +kernel
private theorem refit40_8_v_2 : pluckerChunk 75 22 22 8 97 4 11 cML_refit40_8_v rIL_refit40_8_v 135 26 41 244377 3892748 = (301713, 6502512) := by decide +kernel
private theorem refit40_8_v_3 : pluckerChunk 75 22 22 8 97 4 11 cML_refit40_8_v rIL_refit40_8_v 135 26 15 301713 6502512 = (303478, 6617912) := by decide +kernel
private theorem refit40_8_v_4 : pluckerChunk 75 22 22 8 97 4 11 cML_refit40_8_v rIL_refit40_8_v 135 15 0 303478 6617912 = (303478, 6617912) := by decide +kernel
private theorem refit40_8_v : pluckerUGFast 75 22 22 8 97 4 = (303478, 6617912) := by
  apply pluckerUGFast_of_chunk cMF_refit40_8_v root_refit40_8_v cm_refit40_8_v rl_refit40_8_v
  rw [show 22 + 97 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refit40_8_v_0]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refit40_8_v_1]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refit40_8_v_2]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refit40_8_v_3]
  exact refit40_8_v_4
private def cML_refit40_8_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_refit40_8_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem cMF_refit40_8_u : cFastB 22 22 8 97 22 22 = 135 := by decide +kernel
private theorem root_refit40_8_u : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_refit40_8_u : buildCMid 22 22 8 97 (nmin (75 + 1) 22) 0 = cML_refit40_8_u := by decide +kernel
private theorem rl_refit40_8_u : buildRInf 7 135 200 1 = rIL_refit40_8_u := by decide +kernel
private theorem refit40_8_u_0 : pluckerChunk 75 22 22 8 97 7 11 cML_refit40_8_u rIL_refit40_8_u 135 26 93 0 0 = (91151, 943003) := by decide +kernel
private theorem refit40_8_u_1 : pluckerChunk 75 22 22 8 97 7 11 cML_refit40_8_u rIL_refit40_8_u 135 26 67 91151 943003 = (225449, 4359111) := by decide +kernel
private theorem refit40_8_u_2 : pluckerChunk 75 22 22 8 97 7 11 cML_refit40_8_u rIL_refit40_8_u 135 26 41 225449 4359111 = (269116, 6492228) := by decide +kernel
private theorem refit40_8_u_3 : pluckerChunk 75 22 22 8 97 7 11 cML_refit40_8_u rIL_refit40_8_u 135 26 15 269116 6492228 = (269345, 6508226) := by decide +kernel
private theorem refit40_8_u_4 : pluckerChunk 75 22 22 8 97 7 11 cML_refit40_8_u rIL_refit40_8_u 135 15 0 269345 6508226 = (269345, 6508226) := by decide +kernel
private theorem refit40_8_u : pluckerUGFast 75 22 22 8 97 7 = (269345, 6508226) := by
  apply pluckerUGFast_of_chunk cMF_refit40_8_u root_refit40_8_u cm_refit40_8_u rl_refit40_8_u
  rw [show 22 + 97 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refit40_8_u_0]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refit40_8_u_1]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refit40_8_u_2]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refit40_8_u_3]
  exact refit40_8_u_4
theorem refit40_8_checked3101_3200 : proved 3101 3200 refit40_8 := by
  change skewCheck 3101 3200 8500000 7 ⟨55,75,22,22,8,4,110⟩ = true
  exact skewCheck_of_vals refit40_8_stats refit40_8_rank refit40_8_u refit40_8_v (by decide +kernel)

def refit40_9 : Device := ⟨⟨51,70,20,20,7,2,83⟩, 25000, 6⟩
private theorem refit40_9_stats : triStatsFast 70 20 20 7 = (6832, 272076, 84700) := by decide +kernel
private theorem refit40_9_rank_0 : triRankChunk 51 20 20 7 70 1 0 = 103241 := by decide +kernel
private theorem refit40_9_rank_1 : triRankChunk 51 20 20 7 1 0 103241 = 103292 := by decide +kernel
private theorem refit40_9_rank : triRankFastB 51 70 20 20 7 = 103292 := by
  apply triRankFastB_of_chunk
  rw [show 70 + 1 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, refit40_9_rank_0]
  exact refit40_9_rank_1
private def cML_refit40_9_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refit40_9_v : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem cMF_refit40_9_v : cFastB 20 20 7 90 20 20 = 112 := by decide +kernel
private theorem root_refit40_9_v : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refit40_9_v : buildCMid 20 20 7 90 (nmin (70 + 1) 20) 0 = cML_refit40_9_v := by decide +kernel
private theorem rl_refit40_9_v : buildRInf 2 112 200 1 = rIL_refit40_9_v := by decide +kernel
private theorem refit40_9_v_0 : pluckerChunk 70 20 20 7 90 2 10 cML_refit40_9_v rIL_refit40_9_v 112 26 84 0 0 = (84686, 469176) := by decide +kernel
private theorem refit40_9_v_1 : pluckerChunk 70 20 20 7 90 2 10 cML_refit40_9_v rIL_refit40_9_v 112 26 58 84686 469176 = (199614, 2788161) := by decide +kernel
private theorem refit40_9_v_2 : pluckerChunk 70 20 20 7 90 2 10 cML_refit40_9_v rIL_refit40_9_v 112 26 32 199614 2788161 = (239503, 4526989) := by decide +kernel
private theorem refit40_9_v_3 : pluckerChunk 70 20 20 7 90 2 10 cML_refit40_9_v rIL_refit40_9_v 112 26 6 239503 4526989 = (240073, 4563012) := by decide +kernel
private theorem refit40_9_v_4 : pluckerChunk 70 20 20 7 90 2 10 cML_refit40_9_v rIL_refit40_9_v 112 6 0 240073 4563012 = (240073, 4563012) := by decide +kernel
private theorem refit40_9_v : pluckerUGFast 70 20 20 7 90 2 = (240073, 4563012) := by
  apply pluckerUGFast_of_chunk cMF_refit40_9_v root_refit40_9_v cm_refit40_9_v rl_refit40_9_v
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, refit40_9_v_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, refit40_9_v_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, refit40_9_v_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, refit40_9_v_3]
  exact refit40_9_v_4
private def cML_refit40_9_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refit40_9_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106]
private theorem cMF_refit40_9_u : cFastB 20 20 7 90 20 20 = 112 := by decide +kernel
private theorem root_refit40_9_u : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refit40_9_u : buildCMid 20 20 7 90 (nmin (70 + 1) 20) 0 = cML_refit40_9_u := by decide +kernel
private theorem rl_refit40_9_u : buildRInf 6 112 200 1 = rIL_refit40_9_u := by decide +kernel
private theorem refit40_9_u_0 : pluckerChunk 70 20 20 7 90 6 10 cML_refit40_9_u rIL_refit40_9_u 112 26 84 0 0 = (78300, 768150) := by decide +kernel
private theorem refit40_9_u_1 : pluckerChunk 70 20 20 7 90 6 10 cML_refit40_9_u rIL_refit40_9_u 112 26 58 78300 768150 = (175852, 3302864) := by decide +kernel
private theorem refit40_9_u_2 : pluckerChunk 70 20 20 7 90 6 10 cML_refit40_9_u rIL_refit40_9_u 112 26 32 175852 3302864 = (199967, 4464415) := by decide +kernel
private theorem refit40_9_u_3 : pluckerChunk 70 20 20 7 90 6 10 cML_refit40_9_u rIL_refit40_9_u 112 26 6 199967 4464415 = (199967, 4464415) := by decide +kernel
private theorem refit40_9_u_4 : pluckerChunk 70 20 20 7 90 6 10 cML_refit40_9_u rIL_refit40_9_u 112 6 0 199967 4464415 = (199967, 4464415) := by decide +kernel
private theorem refit40_9_u : pluckerUGFast 70 20 20 7 90 6 = (199967, 4464415) := by
  apply pluckerUGFast_of_chunk cMF_refit40_9_u root_refit40_9_u cm_refit40_9_u rl_refit40_9_u
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, refit40_9_u_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, refit40_9_u_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, refit40_9_u_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, refit40_9_u_3]
  exact refit40_9_u_4
theorem refit40_9_checked3101_3200 : proved 3101 3200 refit40_9 := by
  change skewCheck 3101 3200 25000 6 ⟨51,70,20,20,7,2,83⟩ = true
  exact skewCheck_of_vals refit40_9_stats refit40_9_rank refit40_9_u refit40_9_v (by decide +kernel)

def refit40_10 : Device := ⟨⟨44,60,17,17,7,1,76⟩, 25000, 5⟩
private theorem refit40_10_stats : triStatsFast 60 17 17 7 = (4620, 157564, 49688) := by decide +kernel
private theorem refit40_10_rank_0 : triRankChunk 44 17 17 7 61 0 0 = 60956 := by decide +kernel
private theorem refit40_10_rank : triRankFastB 44 60 17 17 7 = 60956 := by
  apply triRankFastB_of_chunk
  exact refit40_10_rank_0
private def cML_refit40_10_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_refit40_10_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_refit40_10_v : cFastB 17 17 7 77 17 17 = 88 := by decide +kernel
private theorem root_refit40_10_v : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_refit40_10_v : buildCMid 17 17 7 77 (nmin (60 + 1) 17) 0 = cML_refit40_10_v := by decide +kernel
private theorem rl_refit40_10_v : buildRInf 1 88 200 1 = rIL_refit40_10_v := by decide +kernel
private theorem refit40_10_v_0 : pluckerChunk 60 17 17 7 77 1 9 cML_refit40_10_v rIL_refit40_10_v 88 26 68 0 0 = (63860, 312970) := by decide +kernel
private theorem refit40_10_v_1 : pluckerChunk 60 17 17 7 77 1 9 cML_refit40_10_v rIL_refit40_10_v 88 26 42 63860 312970 = (132672, 1726206) := by decide +kernel
private theorem refit40_10_v_2 : pluckerChunk 60 17 17 7 77 1 9 cML_refit40_10_v rIL_refit40_10_v 88 26 16 132672 1726206 = (146264, 2291984) := by decide +kernel
private theorem refit40_10_v_3 : pluckerChunk 60 17 17 7 77 1 9 cML_refit40_10_v rIL_refit40_10_v 88 16 0 146264 2291984 = (146264, 2291984) := by decide +kernel
private theorem refit40_10_v : pluckerUGFast 60 17 17 7 77 1 = (146264, 2291984) := by
  apply pluckerUGFast_of_chunk cMF_refit40_10_v root_refit40_10_v cm_refit40_10_v rl_refit40_10_v
  rw [show 17 + 77 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, refit40_10_v_0]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, refit40_10_v_1]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, refit40_10_v_2]
  exact refit40_10_v_3
private def cML_refit40_10_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_refit40_10_u : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87]
private theorem cMF_refit40_10_u : cFastB 17 17 7 77 17 17 = 88 := by decide +kernel
private theorem root_refit40_10_u : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_refit40_10_u : buildCMid 17 17 7 77 (nmin (60 + 1) 17) 0 = cML_refit40_10_u := by decide +kernel
private theorem rl_refit40_10_u : buildRInf 5 88 200 1 = rIL_refit40_10_u := by decide +kernel
private theorem refit40_10_u_0 : pluckerChunk 60 17 17 7 77 5 9 cML_refit40_10_u rIL_refit40_10_u 88 26 68 0 0 = (57612, 549940) := by decide +kernel
private theorem refit40_10_u_1 : pluckerChunk 60 17 17 7 77 5 9 cML_refit40_10_u rIL_refit40_10_u 88 26 42 57612 549940 = (111562, 1988858) := by decide +kernel
private theorem refit40_10_u_2 : pluckerChunk 60 17 17 7 77 5 9 cML_refit40_10_u rIL_refit40_10_u 88 26 16 111562 1988858 = (116853, 2234826) := by decide +kernel
private theorem refit40_10_u_3 : pluckerChunk 60 17 17 7 77 5 9 cML_refit40_10_u rIL_refit40_10_u 88 16 0 116853 2234826 = (116853, 2234826) := by decide +kernel
private theorem refit40_10_u : pluckerUGFast 60 17 17 7 77 5 = (116853, 2234826) := by
  apply pluckerUGFast_of_chunk cMF_refit40_10_u root_refit40_10_u cm_refit40_10_u rl_refit40_10_u
  rw [show 17 + 77 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, refit40_10_u_0]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, refit40_10_u_1]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, refit40_10_u_2]
  exact refit40_10_u_3
theorem refit40_10_checked3101_3200 : proved 3101 3200 refit40_10 := by
  change skewCheck 3101 3200 25000 5 ⟨44,60,17,17,7,1,76⟩ = true
  exact skewCheck_of_vals refit40_10_stats refit40_10_rank refit40_10_u refit40_10_v (by decide +kernel)

def refit40_11 : Device := ⟨⟨43,59,17,17,6,1,90⟩, 25000, 5⟩
private theorem refit40_11_stats : triStatsFast 59 17 17 6 = (4326, 145334, 45528) := by decide +kernel
private theorem refit40_11_rank_0 : triRankChunk 43 17 17 6 60 0 0 = 55258 := by decide +kernel
private theorem refit40_11_rank : triRankFastB 43 59 17 17 6 = 55258 := by
  apply triRankFastB_of_chunk
  exact refit40_11_rank_0
private def cML_refit40_11_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_refit40_11_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem cMF_refit40_11_v : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_refit40_11_v : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_refit40_11_v : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_refit40_11_v := by decide +kernel
private theorem rl_refit40_11_v : buildRInf 1 84 200 1 = rIL_refit40_11_v := by decide +kernel
private theorem refit40_11_v_0 : pluckerChunk 59 17 17 6 76 1 9 cML_refit40_11_v rIL_refit40_11_v 84 26 67 0 0 = (60433, 303158) := by decide +kernel
private theorem refit40_11_v_1 : pluckerChunk 59 17 17 6 76 1 9 cML_refit40_11_v rIL_refit40_11_v 84 26 41 60433 303158 = (123349, 1608311) := by decide +kernel
private theorem refit40_11_v_2 : pluckerChunk 59 17 17 6 76 1 9 cML_refit40_11_v rIL_refit40_11_v 84 26 15 123349 1608311 = (134535, 2073276) := by decide +kernel
private theorem refit40_11_v_3 : pluckerChunk 59 17 17 6 76 1 9 cML_refit40_11_v rIL_refit40_11_v 84 15 0 134535 2073276 = (134535, 2073276) := by decide +kernel
private theorem refit40_11_v : pluckerUGFast 59 17 17 6 76 1 = (134535, 2073276) := by
  apply pluckerUGFast_of_chunk cMF_refit40_11_v root_refit40_11_v cm_refit40_11_v rl_refit40_11_v
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refit40_11_v_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refit40_11_v_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refit40_11_v_2]
  exact refit40_11_v_3
private def cML_refit40_11_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_refit40_11_u : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem cMF_refit40_11_u : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_refit40_11_u : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_refit40_11_u : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_refit40_11_u := by decide +kernel
private theorem rl_refit40_11_u : buildRInf 5 84 200 1 = rIL_refit40_11_u := by decide +kernel
private theorem refit40_11_u_0 : pluckerChunk 59 17 17 6 76 5 9 cML_refit40_11_u rIL_refit40_11_u 84 26 67 0 0 = (54416, 524182) := by decide +kernel
private theorem refit40_11_u_1 : pluckerChunk 59 17 17 6 76 5 9 cML_refit40_11_u rIL_refit40_11_u 84 26 41 54416 524182 = (103296, 1832944) := by decide +kernel
private theorem refit40_11_u_2 : pluckerChunk 59 17 17 6 76 5 9 cML_refit40_11_u rIL_refit40_11_u 84 26 15 103296 1832944 = (107322, 2020042) := by decide +kernel
private theorem refit40_11_u_3 : pluckerChunk 59 17 17 6 76 5 9 cML_refit40_11_u rIL_refit40_11_u 84 15 0 107322 2020042 = (107322, 2020042) := by decide +kernel
private theorem refit40_11_u : pluckerUGFast 59 17 17 6 76 5 = (107322, 2020042) := by
  apply pluckerUGFast_of_chunk cMF_refit40_11_u root_refit40_11_u cm_refit40_11_u rl_refit40_11_u
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refit40_11_u_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refit40_11_u_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refit40_11_u_2]
  exact refit40_11_u_3
theorem refit40_11_checked3101_3200 : proved 3101 3200 refit40_11 := by
  change skewCheck 3101 3200 25000 5 ⟨43,59,17,17,6,1,90⟩ = true
  exact skewCheck_of_vals refit40_11_stats refit40_11_rank refit40_11_u refit40_11_v (by decide +kernel)

def refit40_12 : Device := ⟨⟨42,58,16,16,6,1,102⟩, 25000, 5⟩
private theorem refit40_12_stats : triStatsFast 58 16 16 6 = (3927, 129052, 39263) := by decide +kernel
private theorem refit40_12_rank_0 : triRankChunk 42 16 16 6 59 0 0 = 48930 := by decide +kernel
private theorem refit40_12_rank : triRankFastB 42 58 16 16 6 = 48930 := by
  apply triRankFastB_of_chunk
  exact refit40_12_rank_0
private def cML_refit40_12_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_refit40_12_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_refit40_12_v : cFastB 16 16 6 74 16 16 = 77 := by decide +kernel
private theorem root_refit40_12_v : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_refit40_12_v : buildCMid 16 16 6 74 (nmin (58 + 1) 16) 0 = cML_refit40_12_v := by decide +kernel
private theorem rl_refit40_12_v : buildRInf 1 77 200 1 = rIL_refit40_12_v := by decide +kernel
private theorem refit40_12_v_0 : pluckerChunk 58 16 16 6 74 1 8 cML_refit40_12_v rIL_refit40_12_v 77 26 64 0 0 = (56328, 294936) := by decide +kernel
private theorem refit40_12_v_1 : pluckerChunk 58 16 16 6 74 1 8 cML_refit40_12_v rIL_refit40_12_v 77 26 38 56328 294936 = (111014, 1476824) := by decide +kernel
private theorem refit40_12_v_2 : pluckerChunk 58 16 16 6 74 1 8 cML_refit40_12_v rIL_refit40_12_v 77 26 12 111014 1476824 = (119463, 1832009) := by decide +kernel
private theorem refit40_12_v_3 : pluckerChunk 58 16 16 6 74 1 8 cML_refit40_12_v rIL_refit40_12_v 77 12 0 119463 1832009 = (119463, 1832009) := by decide +kernel
private theorem refit40_12_v : pluckerUGFast 58 16 16 6 74 1 = (119463, 1832009) := by
  apply pluckerUGFast_of_chunk cMF_refit40_12_v root_refit40_12_v cm_refit40_12_v rl_refit40_12_v
  rw [show 16 + 74 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, refit40_12_v_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, refit40_12_v_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, refit40_12_v_2]
  exact refit40_12_v_3
private def cML_refit40_12_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_refit40_12_u : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem cMF_refit40_12_u : cFastB 16 16 6 74 16 16 = 77 := by decide +kernel
private theorem root_refit40_12_u : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_refit40_12_u : buildCMid 16 16 6 74 (nmin (58 + 1) 16) 0 = cML_refit40_12_u := by decide +kernel
private theorem rl_refit40_12_u : buildRInf 5 77 200 1 = rIL_refit40_12_u := by decide +kernel
private theorem refit40_12_u_0 : pluckerChunk 58 16 16 6 74 5 8 cML_refit40_12_u rIL_refit40_12_u 77 26 64 0 0 = (50473, 501884) := by decide +kernel
private theorem refit40_12_u_1 : pluckerChunk 58 16 16 6 74 5 8 cML_refit40_12_u rIL_refit40_12_u 77 26 38 50473 501884 = (92528, 1657246) := by decide +kernel
private theorem refit40_12_u_2 : pluckerChunk 58 16 16 6 74 5 8 cML_refit40_12_u rIL_refit40_12_u 77 26 12 92528 1657246 = (95262, 1785455) := by decide +kernel
private theorem refit40_12_u_3 : pluckerChunk 58 16 16 6 74 5 8 cML_refit40_12_u rIL_refit40_12_u 77 12 0 95262 1785455 = (95262, 1785455) := by decide +kernel
private theorem refit40_12_u : pluckerUGFast 58 16 16 6 74 5 = (95262, 1785455) := by
  apply pluckerUGFast_of_chunk cMF_refit40_12_u root_refit40_12_u cm_refit40_12_u rl_refit40_12_u
  rw [show 16 + 74 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, refit40_12_u_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, refit40_12_u_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, refit40_12_u_2]
  exact refit40_12_u_3
theorem refit40_12_checked3101_3200 : proved 3101 3200 refit40_12 := by
  change skewCheck 3101 3200 25000 5 ⟨42,58,16,16,6,1,102⟩ = true
  exact skewCheck_of_vals refit40_12_stats refit40_12_rank refit40_12_u refit40_12_v (by decide +kernel)

def refit40_13 : Device := ⟨⟨47,64,17,17,5,1,117⟩, 25000, 5⟩
private theorem refit40_13_stats : triStatsFast 64 17 17 5 = (4407, 159094, 45180) := by decide +kernel
private theorem refit40_13_rank_0 : triRankChunk 47 17 17 5 65 0 0 = 62958 := by decide +kernel
private theorem refit40_13_rank : triRankFastB 47 64 17 17 5 = 62958 := by
  apply triRankFastB_of_chunk
  exact refit40_13_rank_0
private def cML_refit40_13_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 68, 72, 75, 77]
private def rIL_refit40_13_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_refit40_13_v : cFastB 17 17 5 81 17 17 = 78 := by decide +kernel
private theorem root_refit40_13_v : Nat.sqrt 78 = 8 := by decide +kernel
private theorem cm_refit40_13_v : buildCMid 17 17 5 81 (nmin (64 + 1) 17) 0 = cML_refit40_13_v := by decide +kernel
private theorem rl_refit40_13_v : buildRInf 1 78 200 1 = rIL_refit40_13_v := by decide +kernel
private theorem refit40_13_v_0 : pluckerChunk 64 17 17 5 81 1 8 cML_refit40_13_v rIL_refit40_13_v 78 26 72 0 0 = (63015, 328234) := by decide +kernel
private theorem refit40_13_v_1 : pluckerChunk 64 17 17 5 81 1 8 cML_refit40_13_v rIL_refit40_13_v 78 26 46 63015 328234 = (130704, 1781605) := by decide +kernel
private theorem refit40_13_v_2 : pluckerChunk 64 17 17 5 81 1 8 cML_refit40_13_v rIL_refit40_13_v 78 26 20 130704 1781605 = (147479, 2510713) := by decide +kernel
private theorem refit40_13_v_3 : pluckerChunk 64 17 17 5 81 1 8 cML_refit40_13_v rIL_refit40_13_v 78 20 0 147479 2510713 = (147479, 2510713) := by decide +kernel
private theorem refit40_13_v : pluckerUGFast 64 17 17 5 81 1 = (147479, 2510713) := by
  apply pluckerUGFast_of_chunk cMF_refit40_13_v root_refit40_13_v cm_refit40_13_v rl_refit40_13_v
  rw [show 17 + 81 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, refit40_13_v_0]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, refit40_13_v_1]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, refit40_13_v_2]
  exact refit40_13_v_3
private def cML_refit40_13_u : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 68, 72, 75, 77]
private def rIL_refit40_13_u : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem cMF_refit40_13_u : cFastB 17 17 5 81 17 17 = 78 := by decide +kernel
private theorem root_refit40_13_u : Nat.sqrt 78 = 8 := by decide +kernel
private theorem cm_refit40_13_u : buildCMid 17 17 5 81 (nmin (64 + 1) 17) 0 = cML_refit40_13_u := by decide +kernel
private theorem rl_refit40_13_u : buildRInf 5 78 200 1 = rIL_refit40_13_u := by decide +kernel
private theorem refit40_13_u_0 : pluckerChunk 64 17 17 5 81 5 8 cML_refit40_13_u rIL_refit40_13_u 78 26 72 0 0 = (57349, 562911) := by decide +kernel
private theorem refit40_13_u_1 : pluckerChunk 64 17 17 5 81 5 8 cML_refit40_13_u rIL_refit40_13_u 78 26 46 57349 562911 = (112235, 2074122) := by decide +kernel
private theorem refit40_13_u_2 : pluckerChunk 64 17 17 5 81 5 8 cML_refit40_13_u rIL_refit40_13_u 78 26 20 112235 2074122 = (120225, 2458266) := by decide +kernel
private theorem refit40_13_u_3 : pluckerChunk 64 17 17 5 81 5 8 cML_refit40_13_u rIL_refit40_13_u 78 20 0 120225 2458266 = (120225, 2458266) := by decide +kernel
private theorem refit40_13_u : pluckerUGFast 64 17 17 5 81 5 = (120225, 2458266) := by
  apply pluckerUGFast_of_chunk cMF_refit40_13_u root_refit40_13_u cm_refit40_13_u rl_refit40_13_u
  rw [show 17 + 81 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, refit40_13_u_0]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, refit40_13_u_1]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, refit40_13_u_2]
  exact refit40_13_u_3
theorem refit40_13_checked3101_3200 : proved 3101 3200 refit40_13 := by
  change skewCheck 3101 3200 25000 5 ⟨47,64,17,17,5,1,117⟩ = true
  exact skewCheck_of_vals refit40_13_stats refit40_13_rank refit40_13_u refit40_13_v (by decide +kernel)

def refit40_14 : Device := ⟨⟨63,86,25,25,9,4,86⟩, 25000, 8⟩
private theorem refit40_14_stats : triStatsFast 86 25 25 9 = (12665, 621010, 197530) := by decide +kernel
private theorem refit40_14_rank_0 : triRankChunk 63 25 25 9 70 17 0 = 191404 := by decide +kernel
private theorem refit40_14_rank_1 : triRankChunk 63 25 25 9 17 0 191404 = 236749 := by decide +kernel
private theorem refit40_14_rank : triRankFastB 63 86 25 25 9 = 236749 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, refit40_14_rank_0]
  exact refit40_14_rank_1
private def cML_refit40_14_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_refit40_14_v : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_refit40_14_v : cFastB 25 25 9 111 25 25 = 170 := by decide +kernel
private theorem root_refit40_14_v : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_refit40_14_v : buildCMid 25 25 9 111 (nmin (86 + 1) 25) 0 = cML_refit40_14_v := by decide +kernel
private theorem rl_refit40_14_v : buildRInf 4 170 200 1 = rIL_refit40_14_v := by decide +kernel
private theorem refit40_14_v_0 : pluckerChunk 86 25 25 9 111 4 13 cML_refit40_14_v rIL_refit40_14_v 170 26 110 0 0 = (120030, 835400) := by decide +kernel
private theorem refit40_14_v_1 : pluckerChunk 86 25 25 9 111 4 13 cML_refit40_14_v rIL_refit40_14_v 170 26 84 120030 835400 = (361512, 5427470) := by decide +kernel
private theorem refit40_14_v_2 : pluckerChunk 86 25 25 9 111 4 13 cML_refit40_14_v rIL_refit40_14_v 170 26 58 361512 5427470 = (489172, 11020395) := by decide +kernel
private theorem refit40_14_v_3 : pluckerChunk 86 25 25 9 111 4 13 cML_refit40_14_v rIL_refit40_14_v 170 26 32 489172 11020395 = (512632, 12551870) := by decide +kernel
private theorem refit40_14_v_4 : pluckerChunk 86 25 25 9 111 4 13 cML_refit40_14_v rIL_refit40_14_v 170 26 6 512632 12551870 = (512632, 12551870) := by decide +kernel
private theorem refit40_14_v_5 : pluckerChunk 86 25 25 9 111 4 13 cML_refit40_14_v rIL_refit40_14_v 170 6 0 512632 12551870 = (512632, 12551870) := by decide +kernel
private theorem refit40_14_v : pluckerUGFast 86 25 25 9 111 4 = (512632, 12551870) := by
  apply pluckerUGFast_of_chunk cMF_refit40_14_v root_refit40_14_v cm_refit40_14_v rl_refit40_14_v
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, refit40_14_v_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, refit40_14_v_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, refit40_14_v_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, refit40_14_v_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, refit40_14_v_4]
  exact refit40_14_v_5
private def cML_refit40_14_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_refit40_14_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_refit40_14_u : cFastB 25 25 9 111 25 25 = 170 := by decide +kernel
private theorem root_refit40_14_u : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_refit40_14_u : buildCMid 25 25 9 111 (nmin (86 + 1) 25) 0 = cML_refit40_14_u := by decide +kernel
private theorem rl_refit40_14_u : buildRInf 8 170 200 1 = rIL_refit40_14_u := by decide +kernel
private theorem refit40_14_u_0 : pluckerChunk 86 25 25 9 111 8 13 cML_refit40_14_u rIL_refit40_14_u 170 26 110 0 0 = (113250, 1241480) := by decide +kernel
private theorem refit40_14_u_1 : pluckerChunk 86 25 25 9 111 8 13 cML_refit40_14_u rIL_refit40_14_u 170 26 84 113250 1241480 = (331427, 6516788) := by decide +kernel
private theorem refit40_14_u_2 : pluckerChunk 86 25 25 9 111 8 13 cML_refit40_14_u rIL_refit40_14_u 170 26 58 331427 6516788 = (434777, 11587892) := by decide +kernel
private theorem refit40_14_u_3 : pluckerChunk 86 25 25 9 111 8 13 cML_refit40_14_u rIL_refit40_14_u 170 26 32 434777 11587892 = (445227, 12316572) := by decide +kernel
private theorem refit40_14_u_4 : pluckerChunk 86 25 25 9 111 8 13 cML_refit40_14_u rIL_refit40_14_u 170 26 6 445227 12316572 = (445227, 12316572) := by decide +kernel
private theorem refit40_14_u_5 : pluckerChunk 86 25 25 9 111 8 13 cML_refit40_14_u rIL_refit40_14_u 170 6 0 445227 12316572 = (445227, 12316572) := by decide +kernel
private theorem refit40_14_u : pluckerUGFast 86 25 25 9 111 8 = (445227, 12316572) := by
  apply pluckerUGFast_of_chunk cMF_refit40_14_u root_refit40_14_u cm_refit40_14_u rl_refit40_14_u
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, refit40_14_u_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, refit40_14_u_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, refit40_14_u_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, refit40_14_u_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, refit40_14_u_4]
  exact refit40_14_u_5
theorem refit40_14_checked3101_3200 : proved 3101 3200 refit40_14 := by
  change skewCheck 3101 3200 25000 8 ⟨63,86,25,25,9,4,86⟩ = true
  exact skewCheck_of_vals refit40_14_stats refit40_14_rank refit40_14_u refit40_14_v (by decide +kernel)


end Koala7039.Projection.Cases
