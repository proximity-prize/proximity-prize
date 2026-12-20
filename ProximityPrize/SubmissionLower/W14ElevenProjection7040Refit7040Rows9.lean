import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows8
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refit40_57 : Device := ⟨⟨42,58,16,16,6,4,79⟩, 190, 0⟩
private theorem refit40_57_stats : triStatsFast 58 16 16 6 = (3927, 129052, 39263) := by decide +kernel
private theorem refit40_57_rank_0 : triRankChunk 42 16 16 6 59 0 0 = 48930 := by decide +kernel
private theorem refit40_57_rank : triRankFastB 42 58 16 16 6 = 48930 := by
  apply triRankFastB_of_chunk
  exact refit40_57_rank_0
private def cML_refit40_57_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_refit40_57_v : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70]
private theorem cMF_refit40_57_v : cFastB 16 16 6 74 16 16 = 77 := by decide +kernel
private theorem root_refit40_57_v : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_refit40_57_v : buildCMid 16 16 6 74 (nmin (58 + 1) 16) 0 = cML_refit40_57_v := by decide +kernel
private theorem rl_refit40_57_v : buildRInf 4 77 200 1 = rIL_refit40_57_v := by decide +kernel
private theorem refit40_57_v_0 : pluckerChunk 58 16 16 6 74 4 8 cML_refit40_57_v rIL_refit40_57_v 77 26 64 0 0 = (51834, 458280) := by decide +kernel
private theorem refit40_57_v_1 : pluckerChunk 58 16 16 6 74 4 8 cML_refit40_57_v rIL_refit40_57_v 77 26 38 51834 458280 = (96437, 1632180) := by decide +kernel
private theorem refit40_57_v_2 : pluckerChunk 58 16 16 6 74 4 8 cML_refit40_57_v rIL_refit40_57_v 77 26 12 96437 1632180 = (100064, 1798551) := by decide +kernel
private theorem refit40_57_v_3 : pluckerChunk 58 16 16 6 74 4 8 cML_refit40_57_v rIL_refit40_57_v 77 12 0 100064 1798551 = (100064, 1798551) := by decide +kernel
private theorem refit40_57_v : pluckerUGFast 58 16 16 6 74 4 = (100064, 1798551) := by
  apply pluckerUGFast_of_chunk cMF_refit40_57_v root_refit40_57_v cm_refit40_57_v rl_refit40_57_v
  rw [show 16 + 74 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, refit40_57_v_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, refit40_57_v_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, refit40_57_v_2]
  exact refit40_57_v_3
private def cML_refit40_57_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_refit40_57_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_refit40_57_u : cFastB 16 16 6 74 16 16 = 77 := by decide +kernel
private theorem root_refit40_57_u : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_refit40_57_u : buildCMid 16 16 6 74 (nmin (58 + 1) 16) 0 = cML_refit40_57_u := by decide +kernel
private theorem rl_refit40_57_u : buildRInf 0 77 200 1 = rIL_refit40_57_u := by decide +kernel
private theorem refit40_57_u_0 : pluckerChunk 58 16 16 6 74 0 8 cML_refit40_57_u rIL_refit40_57_u 77 26 64 0 0 = (57995, 226687) := by decide +kernel
private theorem refit40_57_u_1 : pluckerChunk 58 16 16 6 74 0 8 cML_refit40_57_u rIL_refit40_57_u 77 26 38 57995 226687 = (117476, 1378377) := by decide +kernel
private theorem refit40_57_u_2 : pluckerChunk 58 16 16 6 74 0 8 cML_refit40_57_u rIL_refit40_57_u 77 26 12 117476 1378377 = (128905, 1838945) := by decide +kernel
private theorem refit40_57_u_3 : pluckerChunk 58 16 16 6 74 0 8 cML_refit40_57_u rIL_refit40_57_u 77 12 0 128905 1838945 = (128905, 1838945) := by decide +kernel
private theorem refit40_57_u : pluckerUGFast 58 16 16 6 74 0 = (128905, 1838945) := by
  apply pluckerUGFast_of_chunk cMF_refit40_57_u root_refit40_57_u cm_refit40_57_u rl_refit40_57_u
  rw [show 16 + 74 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, refit40_57_u_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, refit40_57_u_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, refit40_57_u_2]
  exact refit40_57_u_3
theorem refit40_57_checked3101_3200 : proved 3101 3200 refit40_57 := by
  change skewCheck 3101 3200 190 0 ⟨42,58,16,16,6,4,79⟩ = true
  exact skewCheck_of_vals refit40_57_stats refit40_57_rank refit40_57_u refit40_57_v (by decide +kernel)

def refit40_58 : Device := ⟨⟨40,55,15,15,5,1,51⟩, 190, 0⟩
private theorem refit40_58_stats : triStatsFast 55 15 15 5 = (3201, 99605, 29460) := by decide +kernel
private theorem refit40_58_rank_0 : triRankChunk 40 15 15 5 56 0 0 = 38340 := by decide +kernel
private theorem refit40_58_rank : triRankFastB 40 55 15 15 5 = 38340 := by
  apply triRankFastB_of_chunk
  exact refit40_58_rank_0
private def cML_refit40_58_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_refit40_58_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem cMF_refit40_58_v : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem root_refit40_58_v : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_refit40_58_v : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_refit40_58_v := by decide +kernel
private theorem rl_refit40_58_v : buildRInf 1 66 200 1 = rIL_refit40_58_v := by decide +kernel
private theorem refit40_58_v_0 : pluckerChunk 55 15 15 5 70 1 8 cML_refit40_58_v rIL_refit40_58_v 66 26 59 0 0 = (47394, 267036) := by decide +kernel
private theorem refit40_58_v_1 : pluckerChunk 55 15 15 5 70 1 8 cML_refit40_58_v rIL_refit40_58_v 66 26 33 47394 267036 = (87720, 1178869) := by decide +kernel
private theorem refit40_58_v_2 : pluckerChunk 55 15 15 5 70 1 8 cML_refit40_58_v rIL_refit40_58_v 66 26 7 87720 1178869 = (91760, 1349470) := by decide +kernel
private theorem refit40_58_v_3 : pluckerChunk 55 15 15 5 70 1 8 cML_refit40_58_v rIL_refit40_58_v 66 7 0 91760 1349470 = (91760, 1349470) := by decide +kernel
private theorem refit40_58_v : pluckerUGFast 55 15 15 5 70 1 = (91760, 1349470) := by
  apply pluckerUGFast_of_chunk cMF_refit40_58_v root_refit40_58_v cm_refit40_58_v rl_refit40_58_v
  rw [show 15 + 70 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, refit40_58_v_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, refit40_58_v_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, refit40_58_v_2]
  exact refit40_58_v_3
private def cML_refit40_58_u : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_refit40_58_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_refit40_58_u : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem root_refit40_58_u : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_refit40_58_u : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_refit40_58_u := by decide +kernel
private theorem rl_refit40_58_u : buildRInf 0 66 200 1 = rIL_refit40_58_u := by decide +kernel
private theorem refit40_58_u_0 : pluckerChunk 55 15 15 5 70 0 8 cML_refit40_58_u rIL_refit40_58_u 66 26 59 0 0 = (48980, 207941) := by decide +kernel
private theorem refit40_58_u_1 : pluckerChunk 55 15 15 5 70 0 8 cML_refit40_58_u rIL_refit40_58_u 66 26 33 48980 207941 = (93352, 1114836) := by decide +kernel
private theorem refit40_58_u_2 : pluckerChunk 55 15 15 5 70 0 8 cML_refit40_58_u rIL_refit40_58_u 66 26 7 93352 1114836 = (99286, 1355110) := by decide +kernel
private theorem refit40_58_u_3 : pluckerChunk 55 15 15 5 70 0 8 cML_refit40_58_u rIL_refit40_58_u 66 7 0 99286 1355110 = (99286, 1355110) := by decide +kernel
private theorem refit40_58_u : pluckerUGFast 55 15 15 5 70 0 = (99286, 1355110) := by
  apply pluckerUGFast_of_chunk cMF_refit40_58_u root_refit40_58_u cm_refit40_58_u rl_refit40_58_u
  rw [show 15 + 70 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, refit40_58_u_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, refit40_58_u_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, refit40_58_u_2]
  exact refit40_58_u_3
theorem refit40_58_checked3101_3200 : proved 3101 3200 refit40_58 := by
  change skewCheck 3101 3200 190 0 ⟨40,55,15,15,5,1,51⟩ = true
  exact skewCheck_of_vals refit40_58_stats refit40_58_rank refit40_58_u refit40_58_v (by decide +kernel)

def refit40_59 : Device := ⟨⟨34,47,13,13,5,0,42⟩, 181, 0⟩
private theorem refit40_59_stats : triStatsFast 47 13 13 5 = (2241, 59688, 18199) := by decide +kernel
private theorem refit40_59_rank_0 : triRankChunk 34 13 13 5 48 0 0 = 22665 := by decide +kernel
private theorem refit40_59_rank : triRankFastB 34 47 13 13 5 = 22665 := by
  apply triRankFastB_of_chunk
  exact refit40_59_rank_0
private def cML_refit40_59_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_refit40_59_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_refit40_59_v : cFastB 13 13 5 60 13 13 = 54 := by decide +kernel
private theorem root_refit40_59_v : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_refit40_59_v : buildCMid 13 13 5 60 (nmin (47 + 1) 13) 0 = cML_refit40_59_v := by decide +kernel
private theorem rl_refit40_59_v : buildRInf 0 54 200 1 = rIL_refit40_59_v := by decide +kernel
private theorem refit40_59_v_0 : pluckerChunk 47 13 13 5 60 0 7 cML_refit40_59_v rIL_refit40_59_v 54 26 47 0 0 = (35302, 166186) := by decide +kernel
private theorem refit40_59_v_1 : pluckerChunk 47 13 13 5 60 0 7 cML_refit40_59_v rIL_refit40_59_v 54 26 21 35302 166186 = (58960, 669347) := by decide +kernel
private theorem refit40_59_v_2 : pluckerChunk 47 13 13 5 60 0 7 cML_refit40_59_v rIL_refit40_59_v 54 21 0 58960 669347 = (59648, 696734) := by decide +kernel
private theorem refit40_59_v : pluckerUGFast 47 13 13 5 60 0 = (59648, 696734) := by
  apply pluckerUGFast_of_chunk cMF_refit40_59_v root_refit40_59_v cm_refit40_59_v rl_refit40_59_v
  rw [show 13 + 60 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, refit40_59_v_0]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, refit40_59_v_1]
  exact refit40_59_v_2
theorem refit40_59_checked3101_3200 : proved 3101 3200 refit40_59 := by
  change skewCheck 3101 3200 181 0 ⟨34,47,13,13,5,0,42⟩ = true
  exact skewCheck_of_vals refit40_59_stats refit40_59_rank refit40_59_v refit40_59_v (by decide +kernel)

def refit40_60 : Device := ⟨⟨31,42,12,12,4,0,58⟩, 190, 0⟩
private theorem refit40_60_stats : triStatsFast 42 12 12 4 = (1665, 39765, 12190) := by decide +kernel
private theorem refit40_60_rank_0 : triRankChunk 31 12 12 4 43 0 0 = 15730 := by decide +kernel
private theorem refit40_60_rank : triRankFastB 31 42 12 12 4 = 15730 := by
  apply triRankFastB_of_chunk
  exact refit40_60_rank_0
private def cML_refit40_60_v : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_refit40_60_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_refit40_60_v : cFastB 12 12 4 54 12 12 = 45 := by decide +kernel
private theorem root_refit40_60_v : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_refit40_60_v : buildCMid 12 12 4 54 (nmin (42 + 1) 12) 0 = cML_refit40_60_v := by decide +kernel
private theorem rl_refit40_60_v : buildRInf 0 45 200 1 = rIL_refit40_60_v := by decide +kernel
private theorem refit40_60_v_0 : pluckerChunk 42 12 12 4 54 0 6 cML_refit40_60_v rIL_refit40_60_v 45 26 40 0 0 = (26493, 135438) := by decide +kernel
private theorem refit40_60_v_1 : pluckerChunk 42 12 12 4 54 0 6 cML_refit40_60_v rIL_refit40_60_v 45 26 14 26493 135438 = (39645, 414183) := by decide +kernel
private theorem refit40_60_v_2 : pluckerChunk 42 12 12 4 54 0 6 cML_refit40_60_v rIL_refit40_60_v 45 14 0 39645 414183 = (39660, 414787) := by decide +kernel
private theorem refit40_60_v : pluckerUGFast 42 12 12 4 54 0 = (39660, 414787) := by
  apply pluckerUGFast_of_chunk cMF_refit40_60_v root_refit40_60_v cm_refit40_60_v rl_refit40_60_v
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refit40_60_v_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refit40_60_v_1]
  exact refit40_60_v_2
theorem refit40_60_checked3101_3200 : proved 3101 3200 refit40_60 := by
  change skewCheck 3101 3200 190 0 ⟨31,42,12,12,4,0,58⟩ = true
  exact skewCheck_of_vals refit40_60_stats refit40_60_rank refit40_60_v refit40_60_v (by decide +kernel)

def refit40_61 : Device := ⟨⟨28,38,11,11,4,0,77⟩, 187, 0⟩
private theorem refit40_61_stats : triStatsFast 38 11 11 4 = (1340, 29000, 9090) := by decide +kernel
private theorem refit40_61_rank_0 : triRankChunk 28 11 11 4 39 0 0 = 11410 := by decide +kernel
private theorem refit40_61_rank : triRankFastB 28 38 11 11 4 = 11410 := by
  apply triRankFastB_of_chunk
  exact refit40_61_rank_0
private def cML_refit40_61_v : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_refit40_61_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_refit40_61_v : cFastB 11 11 4 49 11 11 = 40 := by decide +kernel
private theorem root_refit40_61_v : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_refit40_61_v : buildCMid 11 11 4 49 (nmin (38 + 1) 11) 0 = cML_refit40_61_v := by decide +kernel
private theorem rl_refit40_61_v : buildRInf 0 40 200 1 = rIL_refit40_61_v := by decide +kernel
private theorem refit40_61_v_0 : pluckerChunk 38 11 11 4 49 0 6 cML_refit40_61_v rIL_refit40_61_v 40 26 34 0 0 = (21211, 113725) := by decide +kernel
private theorem refit40_61_v_1 : pluckerChunk 38 11 11 4 49 0 6 cML_refit40_61_v rIL_refit40_61_v 40 26 8 21211 113725 = (28968, 274452) := by decide +kernel
private theorem refit40_61_v_2 : pluckerChunk 38 11 11 4 49 0 6 cML_refit40_61_v rIL_refit40_61_v 40 8 0 28968 274452 = (28968, 274452) := by decide +kernel
private theorem refit40_61_v : pluckerUGFast 38 11 11 4 49 0 = (28968, 274452) := by
  apply pluckerUGFast_of_chunk cMF_refit40_61_v root_refit40_61_v cm_refit40_61_v rl_refit40_61_v
  rw [show 11 + 49 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, refit40_61_v_0]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, refit40_61_v_1]
  exact refit40_61_v_2
theorem refit40_61_checked3101_3200 : proved 3101 3200 refit40_61 := by
  change skewCheck 3101 3200 187 0 ⟨28,38,11,11,4,0,77⟩ = true
  exact skewCheck_of_vals refit40_61_stats refit40_61_rank refit40_61_v refit40_61_v (by decide +kernel)

def refit40_62 : Device := ⟨⟨40,54,16,16,6,2,53⟩, 190, 0⟩
private theorem refit40_62_stats : triStatsFast 54 16 16 6 = (3619, 111650, 36099) := by decide +kernel
private theorem refit40_62_rank_0 : triRankChunk 40 16 16 6 55 0 0 = 43770 := by decide +kernel
private theorem refit40_62_rank : triRankFastB 40 54 16 16 6 = 43770 := by
  apply triRankFastB_of_chunk
  exact refit40_62_rank_0
private def cML_refit40_62_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_refit40_62_v : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72]
private theorem cMF_refit40_62_v : cFastB 16 16 6 70 16 16 = 77 := by decide +kernel
private theorem root_refit40_62_v : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_refit40_62_v : buildCMid 16 16 6 70 (nmin (54 + 1) 16) 0 = cML_refit40_62_v := by decide +kernel
private theorem rl_refit40_62_v : buildRInf 2 77 200 1 = rIL_refit40_62_v := by decide +kernel
private theorem refit40_62_v_0 : pluckerChunk 54 16 16 6 70 2 8 cML_refit40_62_v rIL_refit40_62_v 77 26 60 0 0 = (49906, 323344) := by decide +kernel
private theorem refit40_62_v_1 : pluckerChunk 54 16 16 6 70 2 8 cML_refit40_62_v rIL_refit40_62_v 77 26 34 49906 323344 = (92663, 1308822) := by decide +kernel
private theorem refit40_62_v_2 : pluckerChunk 54 16 16 6 70 2 8 cML_refit40_62_v rIL_refit40_62_v 77 26 8 92663 1308822 = (95812, 1442401) := by decide +kernel
private theorem refit40_62_v_3 : pluckerChunk 54 16 16 6 70 2 8 cML_refit40_62_v rIL_refit40_62_v 77 8 0 95812 1442401 = (95812, 1442401) := by decide +kernel
private theorem refit40_62_v : pluckerUGFast 54 16 16 6 70 2 = (95812, 1442401) := by
  apply pluckerUGFast_of_chunk cMF_refit40_62_v root_refit40_62_v cm_refit40_62_v rl_refit40_62_v
  rw [show 16 + 70 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, refit40_62_v_0]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, refit40_62_v_1]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, refit40_62_v_2]
  exact refit40_62_v_3
private def cML_refit40_62_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_refit40_62_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_refit40_62_u : cFastB 16 16 6 70 16 16 = 77 := by decide +kernel
private theorem root_refit40_62_u : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_refit40_62_u : buildCMid 16 16 6 70 (nmin (54 + 1) 16) 0 = cML_refit40_62_u := by decide +kernel
private theorem rl_refit40_62_u : buildRInf 0 77 200 1 = rIL_refit40_62_u := by decide +kernel
private theorem refit40_62_u_0 : pluckerChunk 54 16 16 6 70 0 8 cML_refit40_62_u rIL_refit40_62_u 77 26 60 0 0 = (53151, 207311) := by decide +kernel
private theorem refit40_62_u_1 : pluckerChunk 54 16 16 6 70 0 8 cML_refit40_62_u rIL_refit40_62_u 77 26 34 53151 207311 = (104624, 1188517) := by decide +kernel
private theorem refit40_62_u_2 : pluckerChunk 54 16 16 6 70 0 8 cML_refit40_62_u rIL_refit40_62_u 77 26 8 104624 1188517 = (111515, 1457833) := by decide +kernel
private theorem refit40_62_u_3 : pluckerChunk 54 16 16 6 70 0 8 cML_refit40_62_u rIL_refit40_62_u 77 8 0 111515 1457833 = (111515, 1457833) := by decide +kernel
private theorem refit40_62_u : pluckerUGFast 54 16 16 6 70 0 = (111515, 1457833) := by
  apply pluckerUGFast_of_chunk cMF_refit40_62_u root_refit40_62_u cm_refit40_62_u rl_refit40_62_u
  rw [show 16 + 70 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, refit40_62_u_0]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, refit40_62_u_1]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, refit40_62_u_2]
  exact refit40_62_u_3
theorem refit40_62_checked3101_3200 : proved 3101 3200 refit40_62 := by
  change skewCheck 3101 3200 190 0 ⟨40,54,16,16,6,2,53⟩ = true
  exact skewCheck_of_vals refit40_62_stats refit40_62_rank refit40_62_u refit40_62_v (by decide +kernel)

def refit40_63 : Device := ⟨⟨40,55,15,15,5,6,338⟩, 190, 0⟩
private theorem refit40_63_stats : triStatsFast 55 15 15 5 = (3201, 99605, 29460) := by decide +kernel
private theorem refit40_63_rank_0 : triRankChunk 40 15 15 5 56 0 0 = 38340 := by decide +kernel
private theorem refit40_63_rank : triRankFastB 40 55 15 15 5 = 38340 := by
  apply triRankFastB_of_chunk
  exact refit40_63_rank_0
private def cML_refit40_63_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_refit40_63_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58]
private theorem cMF_refit40_63_v : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem root_refit40_63_v : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_refit40_63_v : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_refit40_63_v := by decide +kernel
private theorem rl_refit40_63_v : buildRInf 6 66 200 1 = rIL_refit40_63_v := by decide +kernel
private theorem refit40_63_v_0 : pluckerChunk 55 15 15 5 70 6 8 cML_refit40_63_v rIL_refit40_63_v 66 26 59 0 0 = (40908, 466676) := by decide +kernel
private theorem refit40_63_v_1 : pluckerChunk 55 15 15 5 70 6 8 cML_refit40_63_v rIL_refit40_63_v 66 26 33 40908 466676 = (68889, 1277391) := by decide +kernel
private theorem refit40_63_v_2 : pluckerChunk 55 15 15 5 70 6 8 cML_refit40_63_v rIL_refit40_63_v 66 26 7 68889 1277391 = (69413, 1302718) := by decide +kernel
private theorem refit40_63_v_3 : pluckerChunk 55 15 15 5 70 6 8 cML_refit40_63_v rIL_refit40_63_v 66 7 0 69413 1302718 = (69413, 1302718) := by decide +kernel
private theorem refit40_63_v : pluckerUGFast 55 15 15 5 70 6 = (69413, 1302718) := by
  apply pluckerUGFast_of_chunk cMF_refit40_63_v root_refit40_63_v cm_refit40_63_v rl_refit40_63_v
  rw [show 15 + 70 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, refit40_63_v_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, refit40_63_v_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, refit40_63_v_2]
  exact refit40_63_v_3
private def cML_refit40_63_u : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_refit40_63_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_refit40_63_u : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem root_refit40_63_u : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_refit40_63_u : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_refit40_63_u := by decide +kernel
private theorem rl_refit40_63_u : buildRInf 0 66 200 1 = rIL_refit40_63_u := by decide +kernel
private theorem refit40_63_u_0 : pluckerChunk 55 15 15 5 70 0 8 cML_refit40_63_u rIL_refit40_63_u 66 26 59 0 0 = (48980, 207941) := by decide +kernel
private theorem refit40_63_u_1 : pluckerChunk 55 15 15 5 70 0 8 cML_refit40_63_u rIL_refit40_63_u 66 26 33 48980 207941 = (93352, 1114836) := by decide +kernel
private theorem refit40_63_u_2 : pluckerChunk 55 15 15 5 70 0 8 cML_refit40_63_u rIL_refit40_63_u 66 26 7 93352 1114836 = (99286, 1355110) := by decide +kernel
private theorem refit40_63_u_3 : pluckerChunk 55 15 15 5 70 0 8 cML_refit40_63_u rIL_refit40_63_u 66 7 0 99286 1355110 = (99286, 1355110) := by decide +kernel
private theorem refit40_63_u : pluckerUGFast 55 15 15 5 70 0 = (99286, 1355110) := by
  apply pluckerUGFast_of_chunk cMF_refit40_63_u root_refit40_63_u cm_refit40_63_u rl_refit40_63_u
  rw [show 15 + 70 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, refit40_63_u_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, refit40_63_u_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, refit40_63_u_2]
  exact refit40_63_u_3
theorem refit40_63_checked3101_3200 : proved 3101 3200 refit40_63 := by
  change skewCheck 3101 3200 190 0 ⟨40,55,15,15,5,6,338⟩ = true
  exact skewCheck_of_vals refit40_63_stats refit40_63_rank refit40_63_u refit40_63_v (by decide +kernel)


end Koala7039.Projection.Cases
