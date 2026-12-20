import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows6
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refit40_43 : Device := ⟨⟨40,55,15,15,5,1,58⟩, 130, 0⟩
private theorem refit40_43_stats : triStatsFast 55 15 15 5 = (3201, 99605, 29460) := by decide +kernel
private theorem refit40_43_rank_0 : triRankChunk 40 15 15 5 56 0 0 = 38340 := by decide +kernel
private theorem refit40_43_rank : triRankFastB 40 55 15 15 5 = 38340 := by
  apply triRankFastB_of_chunk
  exact refit40_43_rank_0
private def cML_refit40_43_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_refit40_43_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem cMF_refit40_43_v : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem root_refit40_43_v : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_refit40_43_v : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_refit40_43_v := by decide +kernel
private theorem rl_refit40_43_v : buildRInf 1 66 200 1 = rIL_refit40_43_v := by decide +kernel
private theorem refit40_43_v_0 : pluckerChunk 55 15 15 5 70 1 8 cML_refit40_43_v rIL_refit40_43_v 66 26 59 0 0 = (47394, 267036) := by decide +kernel
private theorem refit40_43_v_1 : pluckerChunk 55 15 15 5 70 1 8 cML_refit40_43_v rIL_refit40_43_v 66 26 33 47394 267036 = (87720, 1178869) := by decide +kernel
private theorem refit40_43_v_2 : pluckerChunk 55 15 15 5 70 1 8 cML_refit40_43_v rIL_refit40_43_v 66 26 7 87720 1178869 = (91760, 1349470) := by decide +kernel
private theorem refit40_43_v_3 : pluckerChunk 55 15 15 5 70 1 8 cML_refit40_43_v rIL_refit40_43_v 66 7 0 91760 1349470 = (91760, 1349470) := by decide +kernel
private theorem refit40_43_v : pluckerUGFast 55 15 15 5 70 1 = (91760, 1349470) := by
  apply pluckerUGFast_of_chunk cMF_refit40_43_v root_refit40_43_v cm_refit40_43_v rl_refit40_43_v
  rw [show 15 + 70 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, refit40_43_v_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, refit40_43_v_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, refit40_43_v_2]
  exact refit40_43_v_3
private def cML_refit40_43_u : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_refit40_43_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_refit40_43_u : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem root_refit40_43_u : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_refit40_43_u : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_refit40_43_u := by decide +kernel
private theorem rl_refit40_43_u : buildRInf 0 66 200 1 = rIL_refit40_43_u := by decide +kernel
private theorem refit40_43_u_0 : pluckerChunk 55 15 15 5 70 0 8 cML_refit40_43_u rIL_refit40_43_u 66 26 59 0 0 = (48980, 207941) := by decide +kernel
private theorem refit40_43_u_1 : pluckerChunk 55 15 15 5 70 0 8 cML_refit40_43_u rIL_refit40_43_u 66 26 33 48980 207941 = (93352, 1114836) := by decide +kernel
private theorem refit40_43_u_2 : pluckerChunk 55 15 15 5 70 0 8 cML_refit40_43_u rIL_refit40_43_u 66 26 7 93352 1114836 = (99286, 1355110) := by decide +kernel
private theorem refit40_43_u_3 : pluckerChunk 55 15 15 5 70 0 8 cML_refit40_43_u rIL_refit40_43_u 66 7 0 99286 1355110 = (99286, 1355110) := by decide +kernel
private theorem refit40_43_u : pluckerUGFast 55 15 15 5 70 0 = (99286, 1355110) := by
  apply pluckerUGFast_of_chunk cMF_refit40_43_u root_refit40_43_u cm_refit40_43_u rl_refit40_43_u
  rw [show 15 + 70 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, refit40_43_u_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, refit40_43_u_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, refit40_43_u_2]
  exact refit40_43_u_3
theorem refit40_43_checked3101_3200 : proved 3101 3200 refit40_43 := by
  change skewCheck 3101 3200 130 0 ⟨40,55,15,15,5,1,58⟩ = true
  exact skewCheck_of_vals refit40_43_stats refit40_43_rank refit40_43_u refit40_43_v (by decide +kernel)

def refit40_44 : Device := ⟨⟨34,47,13,13,5,0,46⟩, 130, 0⟩
private theorem refit40_44_stats : triStatsFast 47 13 13 5 = (2241, 59688, 18199) := by decide +kernel
private theorem refit40_44_rank_0 : triRankChunk 34 13 13 5 48 0 0 = 22665 := by decide +kernel
private theorem refit40_44_rank : triRankFastB 34 47 13 13 5 = 22665 := by
  apply triRankFastB_of_chunk
  exact refit40_44_rank_0
private def cML_refit40_44_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_refit40_44_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_refit40_44_v : cFastB 13 13 5 60 13 13 = 54 := by decide +kernel
private theorem root_refit40_44_v : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_refit40_44_v : buildCMid 13 13 5 60 (nmin (47 + 1) 13) 0 = cML_refit40_44_v := by decide +kernel
private theorem rl_refit40_44_v : buildRInf 0 54 200 1 = rIL_refit40_44_v := by decide +kernel
private theorem refit40_44_v_0 : pluckerChunk 47 13 13 5 60 0 7 cML_refit40_44_v rIL_refit40_44_v 54 26 47 0 0 = (35302, 166186) := by decide +kernel
private theorem refit40_44_v_1 : pluckerChunk 47 13 13 5 60 0 7 cML_refit40_44_v rIL_refit40_44_v 54 26 21 35302 166186 = (58960, 669347) := by decide +kernel
private theorem refit40_44_v_2 : pluckerChunk 47 13 13 5 60 0 7 cML_refit40_44_v rIL_refit40_44_v 54 21 0 58960 669347 = (59648, 696734) := by decide +kernel
private theorem refit40_44_v : pluckerUGFast 47 13 13 5 60 0 = (59648, 696734) := by
  apply pluckerUGFast_of_chunk cMF_refit40_44_v root_refit40_44_v cm_refit40_44_v rl_refit40_44_v
  rw [show 13 + 60 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, refit40_44_v_0]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, refit40_44_v_1]
  exact refit40_44_v_2
theorem refit40_44_checked3101_3200 : proved 3101 3200 refit40_44 := by
  change skewCheck 3101 3200 130 0 ⟨34,47,13,13,5,0,46⟩ = true
  exact skewCheck_of_vals refit40_44_stats refit40_44_rank refit40_44_v refit40_44_v (by decide +kernel)

def refit40_45 : Device := ⟨⟨31,42,12,12,5,0,53⟩, 130, 0⟩
private theorem refit40_45_stats : triStatsFast 42 12 12 5 = (1776, 42428, 13409) := by decide +kernel
private theorem refit40_45_rank_0 : triRankChunk 31 12 12 5 43 0 0 = 16755 := by decide +kernel
private theorem refit40_45_rank : triRankFastB 31 42 12 12 5 = 16755 := by
  apply triRankFastB_of_chunk
  exact refit40_45_rank_0
private def cML_refit40_45_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_refit40_45_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_refit40_45_v : cFastB 12 12 5 54 12 12 = 48 := by decide +kernel
private theorem root_refit40_45_v : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_refit40_45_v : buildCMid 12 12 5 54 (nmin (42 + 1) 12) 0 = cML_refit40_45_v := by decide +kernel
private theorem rl_refit40_45_v : buildRInf 0 48 200 1 = rIL_refit40_45_v := by decide +kernel
private theorem refit40_45_v_0 : pluckerChunk 42 12 12 5 54 0 6 cML_refit40_45_v rIL_refit40_45_v 48 26 40 0 0 = (28043, 139483) := by decide +kernel
private theorem refit40_45_v_1 : pluckerChunk 42 12 12 5 54 0 6 cML_refit40_45_v rIL_refit40_45_v 48 26 14 28043 139483 = (42404, 440623) := by decide +kernel
private theorem refit40_45_v_2 : pluckerChunk 42 12 12 5 54 0 6 cML_refit40_45_v rIL_refit40_45_v 48 14 0 42404 440623 = (42428, 441579) := by decide +kernel
private theorem refit40_45_v : pluckerUGFast 42 12 12 5 54 0 = (42428, 441579) := by
  apply pluckerUGFast_of_chunk cMF_refit40_45_v root_refit40_45_v cm_refit40_45_v rl_refit40_45_v
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refit40_45_v_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refit40_45_v_1]
  exact refit40_45_v_2
theorem refit40_45_checked3101_3200 : proved 3101 3200 refit40_45 := by
  change skewCheck 3101 3200 130 0 ⟨31,42,12,12,5,0,53⟩ = true
  exact skewCheck_of_vals refit40_45_stats refit40_45_rank refit40_45_v refit40_45_v (by decide +kernel)

def refit40_46 : Device := ⟨⟨31,42,12,12,4,0,67⟩, 130, 0⟩
private theorem refit40_46_stats : triStatsFast 42 12 12 4 = (1665, 39765, 12190) := by decide +kernel
private theorem refit40_46_rank_0 : triRankChunk 31 12 12 4 43 0 0 = 15730 := by decide +kernel
private theorem refit40_46_rank : triRankFastB 31 42 12 12 4 = 15730 := by
  apply triRankFastB_of_chunk
  exact refit40_46_rank_0
private def cML_refit40_46_v : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_refit40_46_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_refit40_46_v : cFastB 12 12 4 54 12 12 = 45 := by decide +kernel
private theorem root_refit40_46_v : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_refit40_46_v : buildCMid 12 12 4 54 (nmin (42 + 1) 12) 0 = cML_refit40_46_v := by decide +kernel
private theorem rl_refit40_46_v : buildRInf 0 45 200 1 = rIL_refit40_46_v := by decide +kernel
private theorem refit40_46_v_0 : pluckerChunk 42 12 12 4 54 0 6 cML_refit40_46_v rIL_refit40_46_v 45 26 40 0 0 = (26493, 135438) := by decide +kernel
private theorem refit40_46_v_1 : pluckerChunk 42 12 12 4 54 0 6 cML_refit40_46_v rIL_refit40_46_v 45 26 14 26493 135438 = (39645, 414183) := by decide +kernel
private theorem refit40_46_v_2 : pluckerChunk 42 12 12 4 54 0 6 cML_refit40_46_v rIL_refit40_46_v 45 14 0 39645 414183 = (39660, 414787) := by decide +kernel
private theorem refit40_46_v : pluckerUGFast 42 12 12 4 54 0 = (39660, 414787) := by
  apply pluckerUGFast_of_chunk cMF_refit40_46_v root_refit40_46_v cm_refit40_46_v rl_refit40_46_v
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refit40_46_v_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refit40_46_v_1]
  exact refit40_46_v_2
theorem refit40_46_checked3101_3200 : proved 3101 3200 refit40_46 := by
  change skewCheck 3101 3200 130 0 ⟨31,42,12,12,4,0,67⟩ = true
  exact skewCheck_of_vals refit40_46_stats refit40_46_rank refit40_46_v refit40_46_v (by decide +kernel)

def refit40_47 : Device := ⟨⟨28,38,11,11,4,0,93⟩, 130, 0⟩
private theorem refit40_47_stats : triStatsFast 38 11 11 4 = (1340, 29000, 9090) := by decide +kernel
private theorem refit40_47_rank_0 : triRankChunk 28 11 11 4 39 0 0 = 11410 := by decide +kernel
private theorem refit40_47_rank : triRankFastB 28 38 11 11 4 = 11410 := by
  apply triRankFastB_of_chunk
  exact refit40_47_rank_0
private def cML_refit40_47_v : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_refit40_47_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_refit40_47_v : cFastB 11 11 4 49 11 11 = 40 := by decide +kernel
private theorem root_refit40_47_v : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_refit40_47_v : buildCMid 11 11 4 49 (nmin (38 + 1) 11) 0 = cML_refit40_47_v := by decide +kernel
private theorem rl_refit40_47_v : buildRInf 0 40 200 1 = rIL_refit40_47_v := by decide +kernel
private theorem refit40_47_v_0 : pluckerChunk 38 11 11 4 49 0 6 cML_refit40_47_v rIL_refit40_47_v 40 26 34 0 0 = (21211, 113725) := by decide +kernel
private theorem refit40_47_v_1 : pluckerChunk 38 11 11 4 49 0 6 cML_refit40_47_v rIL_refit40_47_v 40 26 8 21211 113725 = (28968, 274452) := by decide +kernel
private theorem refit40_47_v_2 : pluckerChunk 38 11 11 4 49 0 6 cML_refit40_47_v rIL_refit40_47_v 40 8 0 28968 274452 = (28968, 274452) := by decide +kernel
private theorem refit40_47_v : pluckerUGFast 38 11 11 4 49 0 = (28968, 274452) := by
  apply pluckerUGFast_of_chunk cMF_refit40_47_v root_refit40_47_v cm_refit40_47_v rl_refit40_47_v
  rw [show 11 + 49 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, refit40_47_v_0]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, refit40_47_v_1]
  exact refit40_47_v_2
theorem refit40_47_checked3101_3200 : proved 3101 3200 refit40_47 := by
  change skewCheck 3101 3200 130 0 ⟨28,38,11,11,4,0,93⟩ = true
  exact skewCheck_of_vals refit40_47_stats refit40_47_rank refit40_47_v refit40_47_v (by decide +kernel)

def refit40_48 : Device := ⟨⟨44,60,17,17,7,4,75⟩, 130, 0⟩
private theorem refit40_48_stats : triStatsFast 60 17 17 7 = (4620, 157564, 49688) := by decide +kernel
private theorem refit40_48_rank_0 : triRankChunk 44 17 17 7 61 0 0 = 60956 := by decide +kernel
private theorem refit40_48_rank : triRankFastB 44 60 17 17 7 = 60956 := by
  apply triRankFastB_of_chunk
  exact refit40_48_rank_0
private def cML_refit40_48_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_refit40_48_v : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80]
private theorem cMF_refit40_48_v : cFastB 17 17 7 77 17 17 = 88 := by decide +kernel
private theorem root_refit40_48_v : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_refit40_48_v : buildCMid 17 17 7 77 (nmin (60 + 1) 17) 0 = cML_refit40_48_v := by decide +kernel
private theorem rl_refit40_48_v : buildRInf 4 88 200 1 = rIL_refit40_48_v := by decide +kernel
private theorem refit40_48_v_0 : pluckerChunk 60 17 17 7 77 4 9 cML_refit40_48_v rIL_refit40_48_v 88 26 68 0 0 = (59090, 498816) := by decide +kernel
private theorem refit40_48_v_1 : pluckerChunk 60 17 17 7 77 4 9 cML_refit40_48_v rIL_refit40_48_v 88 26 42 59090 498816 = (116056, 1948394) := by decide +kernel
private theorem refit40_48_v_2 : pluckerChunk 60 17 17 7 77 4 9 cML_refit40_48_v rIL_refit40_48_v 88 26 16 116056 1948394 = (122714, 2251180) := by decide +kernel
private theorem refit40_48_v_3 : pluckerChunk 60 17 17 7 77 4 9 cML_refit40_48_v rIL_refit40_48_v 88 16 0 122714 2251180 = (122714, 2251180) := by decide +kernel
private theorem refit40_48_v : pluckerUGFast 60 17 17 7 77 4 = (122714, 2251180) := by
  apply pluckerUGFast_of_chunk cMF_refit40_48_v root_refit40_48_v cm_refit40_48_v rl_refit40_48_v
  rw [show 17 + 77 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, refit40_48_v_0]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, refit40_48_v_1]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, refit40_48_v_2]
  exact refit40_48_v_3
private def cML_refit40_48_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_refit40_48_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_refit40_48_u : cFastB 17 17 7 77 17 17 = 88 := by decide +kernel
private theorem root_refit40_48_u : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_refit40_48_u : buildCMid 17 17 7 77 (nmin (60 + 1) 17) 0 = cML_refit40_48_u := by decide +kernel
private theorem rl_refit40_48_u : buildRInf 0 88 200 1 = rIL_refit40_48_u := by decide +kernel
private theorem refit40_48_u_0 : pluckerChunk 60 17 17 7 77 0 9 cML_refit40_48_u rIL_refit40_48_u 88 26 68 0 0 = (65570, 238599) := by decide +kernel
private theorem refit40_48_u_1 : pluckerChunk 60 17 17 7 77 0 9 cML_refit40_48_u rIL_refit40_48_u 88 26 42 65570 238599 = (139878, 1596046) := by decide +kernel
private theorem refit40_48_u_2 : pluckerChunk 60 17 17 7 77 0 9 cML_refit40_48_u rIL_refit40_48_u 88 26 16 139878 1596046 = (157513, 2299542) := by decide +kernel
private theorem refit40_48_u_3 : pluckerChunk 60 17 17 7 77 0 9 cML_refit40_48_u rIL_refit40_48_u 88 16 0 157513 2299542 = (157513, 2299542) := by decide +kernel
private theorem refit40_48_u : pluckerUGFast 60 17 17 7 77 0 = (157513, 2299542) := by
  apply pluckerUGFast_of_chunk cMF_refit40_48_u root_refit40_48_u cm_refit40_48_u rl_refit40_48_u
  rw [show 17 + 77 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, refit40_48_u_0]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, refit40_48_u_1]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, refit40_48_u_2]
  exact refit40_48_u_3
theorem refit40_48_checked3101_3200 : proved 3101 3200 refit40_48 := by
  change skewCheck 3101 3200 130 0 ⟨44,60,17,17,7,4,75⟩ = true
  exact skewCheck_of_vals refit40_48_stats refit40_48_rank refit40_48_u refit40_48_v (by decide +kernel)

def refit40_49 : Device := ⟨⟨44,60,18,18,7,8,200⟩, 130, 0⟩
private theorem refit40_49_stats : triStatsFast 60 18 18 7 = (4992, 171400, 56384) := by decide +kernel
private theorem refit40_49_rank_0 : triRankChunk 44 18 18 7 61 0 0 = 65271 := by decide +kernel
private theorem refit40_49_rank : triRankFastB 44 60 18 18 7 = 65271 := by
  apply triRankFastB_of_chunk
  exact refit40_49_rank_0
private def cML_refit40_49_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_refit40_49_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88]
private theorem cMF_refit40_49_v : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_refit40_49_v : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_refit40_49_v : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_refit40_49_v := by decide +kernel
private theorem rl_refit40_49_v : buildRInf 8 96 200 1 = rIL_refit40_49_v := by decide +kernel
private theorem refit40_49_v_0 : pluckerChunk 60 18 18 7 78 8 9 cML_refit40_49_v rIL_refit40_49_v 96 26 70 0 0 = (56099, 694033) := by decide +kernel
private theorem refit40_49_v_1 : pluckerChunk 60 18 18 7 78 8 9 cML_refit40_49_v rIL_refit40_49_v 96 26 44 56099 694033 = (107449, 2179335) := by decide +kernel
private theorem refit40_49_v_2 : pluckerChunk 60 18 18 7 78 8 9 cML_refit40_49_v rIL_refit40_49_v 96 26 18 107449 2179335 = (110552, 2329958) := by decide +kernel
private theorem refit40_49_v_3 : pluckerChunk 60 18 18 7 78 8 9 cML_refit40_49_v rIL_refit40_49_v 96 18 0 110552 2329958 = (110552, 2329958) := by decide +kernel
private theorem refit40_49_v : pluckerUGFast 60 18 18 7 78 8 = (110552, 2329958) := by
  apply pluckerUGFast_of_chunk cMF_refit40_49_v root_refit40_49_v cm_refit40_49_v rl_refit40_49_v
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, refit40_49_v_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, refit40_49_v_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, refit40_49_v_2]
  exact refit40_49_v_3
private def cML_refit40_49_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_refit40_49_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_refit40_49_u : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_refit40_49_u : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_refit40_49_u : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_refit40_49_u := by decide +kernel
private theorem rl_refit40_49_u : buildRInf 0 96 200 1 = rIL_refit40_49_u := by decide +kernel
private theorem refit40_49_u_0 : pluckerChunk 60 18 18 7 78 0 9 cML_refit40_49_u rIL_refit40_49_u 96 26 70 0 0 = (68546, 239389) := by decide +kernel
private theorem refit40_49_u_1 : pluckerChunk 60 18 18 7 78 0 9 cML_refit40_49_u rIL_refit40_49_u 96 26 44 68546 239389 = (150859, 1666510) := by decide +kernel
private theorem refit40_49_u_2 : pluckerChunk 60 18 18 7 78 0 9 cML_refit40_49_u rIL_refit40_49_u 96 26 18 150859 1666510 = (171250, 2463168) := by decide +kernel
private theorem refit40_49_u_3 : pluckerChunk 60 18 18 7 78 0 9 cML_refit40_49_u rIL_refit40_49_u 96 18 0 171250 2463168 = (171250, 2463168) := by decide +kernel
private theorem refit40_49_u : pluckerUGFast 60 18 18 7 78 0 = (171250, 2463168) := by
  apply pluckerUGFast_of_chunk cMF_refit40_49_u root_refit40_49_u cm_refit40_49_u rl_refit40_49_u
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, refit40_49_u_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, refit40_49_u_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, refit40_49_u_2]
  exact refit40_49_u_3
theorem refit40_49_checked3101_3200 : proved 3101 3200 refit40_49 := by
  change skewCheck 3101 3200 130 0 ⟨44,60,18,18,7,8,200⟩ = true
  exact skewCheck_of_vals refit40_49_stats refit40_49_rank refit40_49_u refit40_49_v (by decide +kernel)


end Koala7039.Projection.Cases
