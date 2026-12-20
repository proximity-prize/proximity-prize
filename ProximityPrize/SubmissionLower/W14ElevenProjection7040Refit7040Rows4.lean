import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows3
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refit40_22 : Device := ⟨⟨56,76,23,23,9,6,73⟩, 302, 2⟩
private theorem refit40_22_stats : triStatsFast 76 23 23 9 = (9825, 427825, 142355) := by decide +kernel
private theorem refit40_22_rank_0 : triRankChunk 56 23 23 9 70 7 0 = 159270 := by decide +kernel
private theorem refit40_22_rank_1 : triRankChunk 56 23 23 9 7 0 159270 = 163596 := by decide +kernel
private theorem refit40_22_rank : triRankFastB 56 76 23 23 9 = 163596 := by
  apply triRankFastB_of_chunk
  rw [show 76 + 1 = 70 + 7 by decide, triRankChunk_add, Nat.zero_add, refit40_22_rank_0]
  exact refit40_22_rank_1
private def cML_refit40_22_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_refit40_22_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147]
private theorem cMF_refit40_22_v : cFastB 23 23 9 99 23 23 = 150 := by decide +kernel
private theorem root_refit40_22_v : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_refit40_22_v : buildCMid 23 23 9 99 (nmin (76 + 1) 23) 0 = cML_refit40_22_v := by decide +kernel
private theorem rl_refit40_22_v : buildRInf 6 150 200 1 = rIL_refit40_22_v := by decide +kernel
private theorem refit40_22_v_0 : pluckerChunk 76 23 23 9 99 6 12 cML_refit40_22_v rIL_refit40_22_v 150 26 96 0 0 = (97980, 892137) := by decide +kernel
private theorem refit40_22_v_1 : pluckerChunk 76 23 23 9 99 6 12 cML_refit40_22_v rIL_refit40_22_v 150 26 70 97980 892137 = (258214, 4608637) := by decide +kernel
private theorem refit40_22_v_2 : pluckerChunk 76 23 23 9 99 6 12 cML_refit40_22_v rIL_refit40_22_v 150 26 44 258214 4608637 = (317386, 7395067) := by decide +kernel
private theorem refit40_22_v_3 : pluckerChunk 76 23 23 9 99 6 12 cML_refit40_22_v rIL_refit40_22_v 150 26 18 317386 7395067 = (318624, 7478421) := by decide +kernel
private theorem refit40_22_v_4 : pluckerChunk 76 23 23 9 99 6 12 cML_refit40_22_v rIL_refit40_22_v 150 18 0 318624 7478421 = (318624, 7478421) := by decide +kernel
private theorem refit40_22_v : pluckerUGFast 76 23 23 9 99 6 = (318624, 7478421) := by
  apply pluckerUGFast_of_chunk cMF_refit40_22_v root_refit40_22_v cm_refit40_22_v rl_refit40_22_v
  rw [show 23 + 99 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, refit40_22_v_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, refit40_22_v_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, refit40_22_v_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, refit40_22_v_3]
  exact refit40_22_v_4
private def cML_refit40_22_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_refit40_22_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147]
private theorem cMF_refit40_22_u : cFastB 23 23 9 99 23 23 = 150 := by decide +kernel
private theorem root_refit40_22_u : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_refit40_22_u : buildCMid 23 23 9 99 (nmin (76 + 1) 23) 0 = cML_refit40_22_u := by decide +kernel
private theorem rl_refit40_22_u : buildRInf 2 150 200 1 = rIL_refit40_22_u := by decide +kernel
private theorem refit40_22_u_0 : pluckerChunk 76 23 23 9 99 2 12 cML_refit40_22_u rIL_refit40_22_u 150 26 96 0 0 = (104775, 526870) := by decide +kernel
private theorem refit40_22_u_1 : pluckerChunk 76 23 23 9 99 2 12 cML_refit40_22_u rIL_refit40_22_u 150 26 70 104775 526870 = (289091, 3697955) := by decide +kernel
private theorem refit40_22_u_2 : pluckerChunk 76 23 23 9 99 2 12 cML_refit40_22_u rIL_refit40_22_u 150 26 44 289091 3697955 = (373321, 7176322) := by decide +kernel
private theorem refit40_22_u_3 : pluckerChunk 76 23 23 9 99 2 12 cML_refit40_22_u rIL_refit40_22_u 150 26 18 373321 7176322 = (380853, 7637875) := by decide +kernel
private theorem refit40_22_u_4 : pluckerChunk 76 23 23 9 99 2 12 cML_refit40_22_u rIL_refit40_22_u 150 18 0 380853 7637875 = (380853, 7637875) := by decide +kernel
private theorem refit40_22_u : pluckerUGFast 76 23 23 9 99 2 = (380853, 7637875) := by
  apply pluckerUGFast_of_chunk cMF_refit40_22_u root_refit40_22_u cm_refit40_22_u rl_refit40_22_u
  rw [show 23 + 99 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, refit40_22_u_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, refit40_22_u_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, refit40_22_u_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, refit40_22_u_3]
  exact refit40_22_u_4
theorem refit40_22_checked3101_3200 : proved 3101 3200 refit40_22 := by
  change skewCheck 3101 3200 302 2 ⟨56,76,23,23,9,6,73⟩ = true
  exact skewCheck_of_vals refit40_22_stats refit40_22_rank refit40_22_u refit40_22_v (by decide +kernel)

def refit40_23 : Device := ⟨⟨49,67,20,20,8,4,69⟩, 97, 0⟩
private theorem refit40_23_stats : triStatsFast 67 20 20 8 = (6786, 260052, 85626) := by decide +kernel
private theorem refit40_23_rank_0 : triRankChunk 49 20 20 8 68 0 0 = 98324 := by decide +kernel
private theorem refit40_23_rank : triRankFastB 49 67 20 20 8 = 98324 := by
  apply triRankFastB_of_chunk
  exact refit40_23_rank_0
private def cML_refit40_23_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_refit40_23_v : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114]
private theorem cMF_refit40_23_v : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_refit40_23_v : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_refit40_23_v : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_refit40_23_v := by decide +kernel
private theorem rl_refit40_23_v : buildRInf 4 117 200 1 = rIL_refit40_23_v := by decide +kernel
private theorem refit40_23_v_0 : pluckerChunk 67 20 20 8 87 4 10 cML_refit40_23_v rIL_refit40_23_v 117 26 81 0 0 = (79178, 601410) := by decide +kernel
private theorem refit40_23_v_1 : pluckerChunk 67 20 20 8 87 4 10 cML_refit40_23_v rIL_refit40_23_v 117 26 55 79178 601410 = (180800, 2939247) := by decide +kernel
private theorem refit40_23_v_2 : pluckerChunk 67 20 20 8 87 4 10 cML_refit40_23_v rIL_refit40_23_v 117 26 29 180800 2939247 = (206024, 4077469) := by decide +kernel
private theorem refit40_23_v_3 : pluckerChunk 67 20 20 8 87 4 10 cML_refit40_23_v rIL_refit40_23_v 117 26 3 206024 4077469 = (206024, 4077469) := by decide +kernel
private theorem refit40_23_v_4 : pluckerChunk 67 20 20 8 87 4 10 cML_refit40_23_v rIL_refit40_23_v 117 3 0 206024 4077469 = (206024, 4077469) := by decide +kernel
private theorem refit40_23_v : pluckerUGFast 67 20 20 8 87 4 = (206024, 4077469) := by
  apply pluckerUGFast_of_chunk cMF_refit40_23_v root_refit40_23_v cm_refit40_23_v rl_refit40_23_v
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, refit40_23_v_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, refit40_23_v_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, refit40_23_v_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, refit40_23_v_3]
  exact refit40_23_v_4
private def cML_refit40_23_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_refit40_23_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem cMF_refit40_23_u : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_refit40_23_u : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_refit40_23_u : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_refit40_23_u := by decide +kernel
private theorem rl_refit40_23_u : buildRInf 0 117 200 1 = rIL_refit40_23_u := by decide +kernel
private theorem refit40_23_u_0 : pluckerChunk 67 20 20 8 87 0 10 cML_refit40_23_u rIL_refit40_23_u 117 26 81 0 0 = (85945, 275064) := by decide +kernel
private theorem refit40_23_u_1 : pluckerChunk 67 20 20 8 87 0 10 cML_refit40_23_u rIL_refit40_23_u 117 26 55 85945 275064 = (211034, 2229660) := by decide +kernel
private theorem refit40_23_u_2 : pluckerChunk 67 20 20 8 87 0 10 cML_refit40_23_u rIL_refit40_23_u 117 26 29 211034 2229660 = (258449, 4073015) := by decide +kernel
private theorem refit40_23_u_3 : pluckerChunk 67 20 20 8 87 0 10 cML_refit40_23_u rIL_refit40_23_u 117 26 3 258449 4073015 = (259884, 4156234) := by decide +kernel
private theorem refit40_23_u_4 : pluckerChunk 67 20 20 8 87 0 10 cML_refit40_23_u rIL_refit40_23_u 117 3 0 259884 4156234 = (259884, 4156234) := by decide +kernel
private theorem refit40_23_u : pluckerUGFast 67 20 20 8 87 0 = (259884, 4156234) := by
  apply pluckerUGFast_of_chunk cMF_refit40_23_u root_refit40_23_u cm_refit40_23_u rl_refit40_23_u
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, refit40_23_u_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, refit40_23_u_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, refit40_23_u_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, refit40_23_u_3]
  exact refit40_23_u_4
theorem refit40_23_checked3101_3200 : proved 3101 3200 refit40_23 := by
  change skewCheck 3101 3200 97 0 ⟨49,67,20,20,8,4,69⟩ = true
  exact skewCheck_of_vals refit40_23_stats refit40_23_rank refit40_23_u refit40_23_v (by decide +kernel)

def refit40_24 : Device := ⟨⟨44,60,17,17,7,2,58⟩, 100, 0⟩
private theorem refit40_24_stats : triStatsFast 60 17 17 7 = (4620, 157564, 49688) := by decide +kernel
private theorem refit40_24_rank_0 : triRankChunk 44 17 17 7 61 0 0 = 60956 := by decide +kernel
private theorem refit40_24_rank : triRankFastB 44 60 17 17 7 = 60956 := by
  apply triRankFastB_of_chunk
  exact refit40_24_rank_0
private def cML_refit40_24_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_refit40_24_v : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem cMF_refit40_24_v : cFastB 17 17 7 77 17 17 = 88 := by decide +kernel
private theorem root_refit40_24_v : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_refit40_24_v : buildCMid 17 17 7 77 (nmin (60 + 1) 17) 0 = cML_refit40_24_v := by decide +kernel
private theorem rl_refit40_24_v : buildRInf 2 88 200 1 = rIL_refit40_24_v := by decide +kernel
private theorem refit40_24_v_0 : pluckerChunk 60 17 17 7 77 2 9 cML_refit40_24_v rIL_refit40_24_v 88 26 68 0 0 = (62203, 381146) := by decide +kernel
private theorem refit40_24_v_1 : pluckerChunk 60 17 17 7 77 2 9 cML_refit40_24_v rIL_refit40_24_v 88 26 42 62203 381146 = (126444, 1822467) := by decide +kernel
private theorem refit40_24_v_2 : pluckerChunk 60 17 17 7 77 2 9 cML_refit40_24_v rIL_refit40_24_v 88 26 16 126444 1822467 = (137070, 2280359) := by decide +kernel
private theorem refit40_24_v_3 : pluckerChunk 60 17 17 7 77 2 9 cML_refit40_24_v rIL_refit40_24_v 88 16 0 137070 2280359 = (137070, 2280359) := by decide +kernel
private theorem refit40_24_v : pluckerUGFast 60 17 17 7 77 2 = (137070, 2280359) := by
  apply pluckerUGFast_of_chunk cMF_refit40_24_v root_refit40_24_v cm_refit40_24_v rl_refit40_24_v
  rw [show 17 + 77 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, refit40_24_v_0]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, refit40_24_v_1]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, refit40_24_v_2]
  exact refit40_24_v_3
private def cML_refit40_24_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_refit40_24_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_refit40_24_u : cFastB 17 17 7 77 17 17 = 88 := by decide +kernel
private theorem root_refit40_24_u : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_refit40_24_u : buildCMid 17 17 7 77 (nmin (60 + 1) 17) 0 = cML_refit40_24_u := by decide +kernel
private theorem rl_refit40_24_u : buildRInf 0 88 200 1 = rIL_refit40_24_u := by decide +kernel
private theorem refit40_24_u_0 : pluckerChunk 60 17 17 7 77 0 9 cML_refit40_24_u rIL_refit40_24_u 88 26 68 0 0 = (65570, 238599) := by decide +kernel
private theorem refit40_24_u_1 : pluckerChunk 60 17 17 7 77 0 9 cML_refit40_24_u rIL_refit40_24_u 88 26 42 65570 238599 = (139878, 1596046) := by decide +kernel
private theorem refit40_24_u_2 : pluckerChunk 60 17 17 7 77 0 9 cML_refit40_24_u rIL_refit40_24_u 88 26 16 139878 1596046 = (157513, 2299542) := by decide +kernel
private theorem refit40_24_u_3 : pluckerChunk 60 17 17 7 77 0 9 cML_refit40_24_u rIL_refit40_24_u 88 16 0 157513 2299542 = (157513, 2299542) := by decide +kernel
private theorem refit40_24_u : pluckerUGFast 60 17 17 7 77 0 = (157513, 2299542) := by
  apply pluckerUGFast_of_chunk cMF_refit40_24_u root_refit40_24_u cm_refit40_24_u rl_refit40_24_u
  rw [show 17 + 77 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, refit40_24_u_0]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, refit40_24_u_1]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, refit40_24_u_2]
  exact refit40_24_u_3
theorem refit40_24_checked3101_3200 : proved 3101 3200 refit40_24 := by
  change skewCheck 3101 3200 100 0 ⟨44,60,17,17,7,2,58⟩ = true
  exact skewCheck_of_vals refit40_24_stats refit40_24_rank refit40_24_u refit40_24_v (by decide +kernel)

def refit40_25 : Device := ⟨⟨40,54,16,16,6,1,53⟩, 100, 0⟩
private theorem refit40_25_stats : triStatsFast 54 16 16 6 = (3619, 111650, 36099) := by decide +kernel
private theorem refit40_25_rank_0 : triRankChunk 40 16 16 6 55 0 0 = 43770 := by decide +kernel
private theorem refit40_25_rank : triRankFastB 40 54 16 16 6 = 43770 := by
  apply triRankFastB_of_chunk
  exact refit40_25_rank_0
private def cML_refit40_25_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_refit40_25_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_refit40_25_v : cFastB 16 16 6 70 16 16 = 77 := by decide +kernel
private theorem root_refit40_25_v : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_refit40_25_v : buildCMid 16 16 6 70 (nmin (54 + 1) 16) 0 = cML_refit40_25_v := by decide +kernel
private theorem rl_refit40_25_v : buildRInf 1 77 200 1 = rIL_refit40_25_v := by decide +kernel
private theorem refit40_25_v_0 : pluckerChunk 54 16 16 6 70 1 8 cML_refit40_25_v rIL_refit40_25_v 77 26 60 0 0 = (51484, 268892) := by decide +kernel
private theorem refit40_25_v_1 : pluckerChunk 54 16 16 6 70 1 8 cML_refit40_25_v rIL_refit40_25_v 77 26 34 51484 268892 = (98162, 1261116) := by decide +kernel
private theorem refit40_25_v_2 : pluckerChunk 54 16 16 6 70 1 8 cML_refit40_25_v rIL_refit40_25_v 77 26 8 98162 1261116 = (102817, 1451437) := by decide +kernel
private theorem refit40_25_v_3 : pluckerChunk 54 16 16 6 70 1 8 cML_refit40_25_v rIL_refit40_25_v 77 8 0 102817 1451437 = (102817, 1451437) := by decide +kernel
private theorem refit40_25_v : pluckerUGFast 54 16 16 6 70 1 = (102817, 1451437) := by
  apply pluckerUGFast_of_chunk cMF_refit40_25_v root_refit40_25_v cm_refit40_25_v rl_refit40_25_v
  rw [show 16 + 70 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, refit40_25_v_0]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, refit40_25_v_1]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, refit40_25_v_2]
  exact refit40_25_v_3
private def cML_refit40_25_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_refit40_25_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_refit40_25_u : cFastB 16 16 6 70 16 16 = 77 := by decide +kernel
private theorem root_refit40_25_u : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_refit40_25_u : buildCMid 16 16 6 70 (nmin (54 + 1) 16) 0 = cML_refit40_25_u := by decide +kernel
private theorem rl_refit40_25_u : buildRInf 0 77 200 1 = rIL_refit40_25_u := by decide +kernel
private theorem refit40_25_u_0 : pluckerChunk 54 16 16 6 70 0 8 cML_refit40_25_u rIL_refit40_25_u 77 26 60 0 0 = (53151, 207311) := by decide +kernel
private theorem refit40_25_u_1 : pluckerChunk 54 16 16 6 70 0 8 cML_refit40_25_u rIL_refit40_25_u 77 26 34 53151 207311 = (104624, 1188517) := by decide +kernel
private theorem refit40_25_u_2 : pluckerChunk 54 16 16 6 70 0 8 cML_refit40_25_u rIL_refit40_25_u 77 26 8 104624 1188517 = (111515, 1457833) := by decide +kernel
private theorem refit40_25_u_3 : pluckerChunk 54 16 16 6 70 0 8 cML_refit40_25_u rIL_refit40_25_u 77 8 0 111515 1457833 = (111515, 1457833) := by decide +kernel
private theorem refit40_25_u : pluckerUGFast 54 16 16 6 70 0 = (111515, 1457833) := by
  apply pluckerUGFast_of_chunk cMF_refit40_25_u root_refit40_25_u cm_refit40_25_u rl_refit40_25_u
  rw [show 16 + 70 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, refit40_25_u_0]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, refit40_25_u_1]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, refit40_25_u_2]
  exact refit40_25_u_3
theorem refit40_25_checked3101_3200 : proved 3101 3200 refit40_25 := by
  change skewCheck 3101 3200 100 0 ⟨40,54,16,16,6,1,53⟩ = true
  exact skewCheck_of_vals refit40_25_stats refit40_25_rank refit40_25_u refit40_25_v (by decide +kernel)

def refit40_26 : Device := ⟨⟨36,49,14,14,5,1,73⟩, 97, 0⟩
private theorem refit40_26_stats : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem refit40_26_rank_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem refit40_26_rank : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact refit40_26_rank_0
private def cML_refit40_26_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_refit40_26_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem cMF_refit40_26_v : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_refit40_26_v : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_refit40_26_v : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_refit40_26_v := by decide +kernel
private theorem rl_refit40_26_v : buildRInf 1 60 200 1 = rIL_refit40_26_v := by decide +kernel
private theorem refit40_26_v_0 : pluckerChunk 49 14 14 5 63 1 7 cML_refit40_26_v rIL_refit40_26_v 60 26 51 0 0 = (38402, 225891) := by decide +kernel
private theorem refit40_26_v_1 : pluckerChunk 49 14 14 5 63 1 7 cML_refit40_26_v rIL_refit40_26_v 60 26 25 38402 225891 = (64963, 828344) := by decide +kernel
private theorem refit40_26_v_2 : pluckerChunk 49 14 14 5 63 1 7 cML_refit40_26_v rIL_refit40_26_v 60 25 0 64963 828344 = (65757, 861247) := by decide +kernel
private theorem refit40_26_v : pluckerUGFast 49 14 14 5 63 1 = (65757, 861247) := by
  apply pluckerUGFast_of_chunk cMF_refit40_26_v root_refit40_26_v cm_refit40_26_v rl_refit40_26_v
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, refit40_26_v_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, refit40_26_v_1]
  exact refit40_26_v_2
private def cML_refit40_26_u : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_refit40_26_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_refit40_26_u : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_refit40_26_u : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_refit40_26_u : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_refit40_26_u := by decide +kernel
private theorem rl_refit40_26_u : buildRInf 0 60 200 1 = rIL_refit40_26_u := by decide +kernel
private theorem refit40_26_u_0 : pluckerChunk 49 14 14 5 63 0 7 cML_refit40_26_u rIL_refit40_26_u 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem refit40_26_u_1 : pluckerChunk 49 14 14 5 63 0 7 cML_refit40_26_u rIL_refit40_26_u 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem refit40_26_u_2 : pluckerChunk 49 14 14 5 63 0 7 cML_refit40_26_u rIL_refit40_26_u 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem refit40_26_u : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_refit40_26_u root_refit40_26_u cm_refit40_26_u rl_refit40_26_u
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, refit40_26_u_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, refit40_26_u_1]
  exact refit40_26_u_2
theorem refit40_26_checked3101_3200 : proved 3101 3200 refit40_26 := by
  change skewCheck 3101 3200 97 0 ⟨36,49,14,14,5,1,73⟩ = true
  exact skewCheck_of_vals refit40_26_stats refit40_26_rank refit40_26_u refit40_26_v (by decide +kernel)

def refit40_27 : Device := ⟨⟨33,45,13,13,5,0,56⟩, 85, 0⟩
private theorem refit40_27_stats : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel
private theorem refit40_27_rank_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
private theorem refit40_27_rank : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact refit40_27_rank_0
private def cML_refit40_27_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_refit40_27_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_refit40_27_v : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_refit40_27_v : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_refit40_27_v : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_refit40_27_v := by decide +kernel
private theorem rl_refit40_27_v : buildRInf 0 54 200 1 = rIL_refit40_27_v := by decide +kernel
private theorem refit40_27_v_0 : pluckerChunk 45 13 13 5 58 0 7 cML_refit40_27_v rIL_refit40_27_v 54 26 45 0 0 = (33396, 156656) := by decide +kernel
private theorem refit40_27_v_1 : pluckerChunk 45 13 13 5 58 0 7 cML_refit40_27_v rIL_refit40_27_v 54 26 19 33396 156656 = (54302, 592623) := by decide +kernel
private theorem refit40_27_v_2 : pluckerChunk 45 13 13 5 58 0 7 cML_refit40_27_v rIL_refit40_27_v 54 19 0 54302 592623 = (54628, 605457) := by decide +kernel
private theorem refit40_27_v : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk cMF_refit40_27_v root_refit40_27_v cm_refit40_27_v rl_refit40_27_v
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, refit40_27_v_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, refit40_27_v_1]
  exact refit40_27_v_2
theorem refit40_27_checked3101_3200 : proved 3101 3200 refit40_27 := by
  change skewCheck 3101 3200 85 0 ⟨33,45,13,13,5,0,56⟩ = true
  exact skewCheck_of_vals refit40_27_stats refit40_27_rank refit40_27_v refit40_27_v (by decide +kernel)

def refit40_28 : Device := ⟨⟨31,42,12,12,5,0,60⟩, 100, 0⟩
private theorem refit40_28_stats : triStatsFast 42 12 12 5 = (1776, 42428, 13409) := by decide +kernel
private theorem refit40_28_rank_0 : triRankChunk 31 12 12 5 43 0 0 = 16755 := by decide +kernel
private theorem refit40_28_rank : triRankFastB 31 42 12 12 5 = 16755 := by
  apply triRankFastB_of_chunk
  exact refit40_28_rank_0
private def cML_refit40_28_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_refit40_28_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_refit40_28_v : cFastB 12 12 5 54 12 12 = 48 := by decide +kernel
private theorem root_refit40_28_v : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_refit40_28_v : buildCMid 12 12 5 54 (nmin (42 + 1) 12) 0 = cML_refit40_28_v := by decide +kernel
private theorem rl_refit40_28_v : buildRInf 0 48 200 1 = rIL_refit40_28_v := by decide +kernel
private theorem refit40_28_v_0 : pluckerChunk 42 12 12 5 54 0 6 cML_refit40_28_v rIL_refit40_28_v 48 26 40 0 0 = (28043, 139483) := by decide +kernel
private theorem refit40_28_v_1 : pluckerChunk 42 12 12 5 54 0 6 cML_refit40_28_v rIL_refit40_28_v 48 26 14 28043 139483 = (42404, 440623) := by decide +kernel
private theorem refit40_28_v_2 : pluckerChunk 42 12 12 5 54 0 6 cML_refit40_28_v rIL_refit40_28_v 48 14 0 42404 440623 = (42428, 441579) := by decide +kernel
private theorem refit40_28_v : pluckerUGFast 42 12 12 5 54 0 = (42428, 441579) := by
  apply pluckerUGFast_of_chunk cMF_refit40_28_v root_refit40_28_v cm_refit40_28_v rl_refit40_28_v
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refit40_28_v_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refit40_28_v_1]
  exact refit40_28_v_2
theorem refit40_28_checked3101_3200 : proved 3101 3200 refit40_28 := by
  change skewCheck 3101 3200 100 0 ⟨31,42,12,12,5,0,60⟩ = true
  exact skewCheck_of_vals refit40_28_stats refit40_28_rank refit40_28_v refit40_28_v (by decide +kernel)


end Koala7039.Projection.Cases
