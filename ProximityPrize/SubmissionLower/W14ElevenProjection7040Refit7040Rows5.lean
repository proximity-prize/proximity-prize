import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows4
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refit40_29 : Device := ⟨⟨31,42,12,12,4,0,80⟩, 100, 0⟩
private theorem refit40_29_stats : triStatsFast 42 12 12 4 = (1665, 39765, 12190) := by decide +kernel
private theorem refit40_29_rank_0 : triRankChunk 31 12 12 4 43 0 0 = 15730 := by decide +kernel
private theorem refit40_29_rank : triRankFastB 31 42 12 12 4 = 15730 := by
  apply triRankFastB_of_chunk
  exact refit40_29_rank_0
private def cML_refit40_29_v : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_refit40_29_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_refit40_29_v : cFastB 12 12 4 54 12 12 = 45 := by decide +kernel
private theorem root_refit40_29_v : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_refit40_29_v : buildCMid 12 12 4 54 (nmin (42 + 1) 12) 0 = cML_refit40_29_v := by decide +kernel
private theorem rl_refit40_29_v : buildRInf 0 45 200 1 = rIL_refit40_29_v := by decide +kernel
private theorem refit40_29_v_0 : pluckerChunk 42 12 12 4 54 0 6 cML_refit40_29_v rIL_refit40_29_v 45 26 40 0 0 = (26493, 135438) := by decide +kernel
private theorem refit40_29_v_1 : pluckerChunk 42 12 12 4 54 0 6 cML_refit40_29_v rIL_refit40_29_v 45 26 14 26493 135438 = (39645, 414183) := by decide +kernel
private theorem refit40_29_v_2 : pluckerChunk 42 12 12 4 54 0 6 cML_refit40_29_v rIL_refit40_29_v 45 14 0 39645 414183 = (39660, 414787) := by decide +kernel
private theorem refit40_29_v : pluckerUGFast 42 12 12 4 54 0 = (39660, 414787) := by
  apply pluckerUGFast_of_chunk cMF_refit40_29_v root_refit40_29_v cm_refit40_29_v rl_refit40_29_v
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refit40_29_v_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refit40_29_v_1]
  exact refit40_29_v_2
theorem refit40_29_checked3101_3200 : proved 3101 3200 refit40_29 := by
  change skewCheck 3101 3200 100 0 ⟨31,42,12,12,4,0,80⟩ = true
  exact skewCheck_of_vals refit40_29_stats refit40_29_rank refit40_29_v refit40_29_v (by decide +kernel)

def refit40_30 : Device := ⟨⟨28,38,11,11,4,0,119⟩, 100, 0⟩
private theorem refit40_30_stats : triStatsFast 38 11 11 4 = (1340, 29000, 9090) := by decide +kernel
private theorem refit40_30_rank_0 : triRankChunk 28 11 11 4 39 0 0 = 11410 := by decide +kernel
private theorem refit40_30_rank : triRankFastB 28 38 11 11 4 = 11410 := by
  apply triRankFastB_of_chunk
  exact refit40_30_rank_0
private def cML_refit40_30_v : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_refit40_30_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_refit40_30_v : cFastB 11 11 4 49 11 11 = 40 := by decide +kernel
private theorem root_refit40_30_v : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_refit40_30_v : buildCMid 11 11 4 49 (nmin (38 + 1) 11) 0 = cML_refit40_30_v := by decide +kernel
private theorem rl_refit40_30_v : buildRInf 0 40 200 1 = rIL_refit40_30_v := by decide +kernel
private theorem refit40_30_v_0 : pluckerChunk 38 11 11 4 49 0 6 cML_refit40_30_v rIL_refit40_30_v 40 26 34 0 0 = (21211, 113725) := by decide +kernel
private theorem refit40_30_v_1 : pluckerChunk 38 11 11 4 49 0 6 cML_refit40_30_v rIL_refit40_30_v 40 26 8 21211 113725 = (28968, 274452) := by decide +kernel
private theorem refit40_30_v_2 : pluckerChunk 38 11 11 4 49 0 6 cML_refit40_30_v rIL_refit40_30_v 40 8 0 28968 274452 = (28968, 274452) := by decide +kernel
private theorem refit40_30_v : pluckerUGFast 38 11 11 4 49 0 = (28968, 274452) := by
  apply pluckerUGFast_of_chunk cMF_refit40_30_v root_refit40_30_v cm_refit40_30_v rl_refit40_30_v
  rw [show 11 + 49 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, refit40_30_v_0]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, refit40_30_v_1]
  exact refit40_30_v_2
theorem refit40_30_checked3101_3200 : proved 3101 3200 refit40_30 := by
  change skewCheck 3101 3200 100 0 ⟨28,38,11,11,4,0,119⟩ = true
  exact skewCheck_of_vals refit40_30_stats refit40_30_rank refit40_30_v refit40_30_v (by decide +kernel)

def refit40_31 : Device := ⟨⟨52,71,21,21,8,9,151⟩, 100, 0⟩
private theorem refit40_31_stats : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem refit40_31_rank_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem refit40_31_rank_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
private theorem refit40_31_rank : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, refit40_31_rank_0]
  exact refit40_31_rank_1
private def cML_refit40_31_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_refit40_31_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121]
private theorem cMF_refit40_31_v : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_refit40_31_v : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_refit40_31_v : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_refit40_31_v := by decide +kernel
private theorem rl_refit40_31_v : buildRInf 9 126 200 1 = rIL_refit40_31_v := by decide +kernel
private theorem refit40_31_v_0 : pluckerChunk 71 21 21 8 92 9 11 cML_refit40_31_v rIL_refit40_31_v 126 26 87 0 0 = (79624, 1000668) := by decide +kernel
private theorem refit40_31_v_1 : pluckerChunk 71 21 21 8 92 9 11 cML_refit40_31_v rIL_refit40_31_v 126 26 61 79624 1000668 = (183442, 3932077) := by decide +kernel
private theorem refit40_31_v_2 : pluckerChunk 71 21 21 8 92 9 11 cML_refit40_31_v rIL_refit40_31_v 126 26 35 183442 3932077 = (206060, 5063397) := by decide +kernel
private theorem refit40_31_v_3 : pluckerChunk 71 21 21 8 92 9 11 cML_refit40_31_v rIL_refit40_31_v 126 26 9 206060 5063397 = (206060, 5063397) := by decide +kernel
private theorem refit40_31_v_4 : pluckerChunk 71 21 21 8 92 9 11 cML_refit40_31_v rIL_refit40_31_v 126 9 0 206060 5063397 = (206060, 5063397) := by decide +kernel
private theorem refit40_31_v : pluckerUGFast 71 21 21 8 92 9 = (206060, 5063397) := by
  apply pluckerUGFast_of_chunk cMF_refit40_31_v root_refit40_31_v cm_refit40_31_v rl_refit40_31_v
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, refit40_31_v_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, refit40_31_v_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, refit40_31_v_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, refit40_31_v_3]
  exact refit40_31_v_4
private def cML_refit40_31_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_refit40_31_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_refit40_31_u : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_refit40_31_u : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_refit40_31_u : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_refit40_31_u := by decide +kernel
private theorem rl_refit40_31_u : buildRInf 0 126 200 1 = rIL_refit40_31_u := by decide +kernel
private theorem refit40_31_u_0 : pluckerChunk 71 21 21 8 92 0 11 cML_refit40_31_u rIL_refit40_31_u 126 26 87 0 0 = (94516, 294947) := by decide +kernel
private theorem refit40_31_u_1 : pluckerChunk 71 21 21 8 92 0 11 cML_refit40_31_u rIL_refit40_31_u 126 26 61 94516 294947 = (243598, 2520412) := by decide +kernel
private theorem refit40_31_u_2 : pluckerChunk 71 21 21 8 92 0 11 cML_refit40_31_u rIL_refit40_31_u 126 26 35 243598 2520412 = (309172, 5050697) := by decide +kernel
private theorem refit40_31_u_3 : pluckerChunk 71 21 21 8 92 0 11 cML_refit40_31_u rIL_refit40_31_u 126 26 9 309172 5050697 = (313918, 5326452) := by decide +kernel
private theorem refit40_31_u_4 : pluckerChunk 71 21 21 8 92 0 11 cML_refit40_31_u rIL_refit40_31_u 126 9 0 313918 5326452 = (313918, 5326452) := by decide +kernel
private theorem refit40_31_u : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk cMF_refit40_31_u root_refit40_31_u cm_refit40_31_u rl_refit40_31_u
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, refit40_31_u_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, refit40_31_u_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, refit40_31_u_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, refit40_31_u_3]
  exact refit40_31_u_4
theorem refit40_31_checked3101_3200 : proved 3101 3200 refit40_31 := by
  change skewCheck 3101 3200 100 0 ⟨52,71,21,21,8,9,151⟩ = true
  exact skewCheck_of_vals refit40_31_stats refit40_31_rank refit40_31_u refit40_31_v (by decide +kernel)

def refit40_32 : Device := ⟨⟨43,59,17,17,6,6,251⟩, 100, 0⟩
private theorem refit40_32_stats : triStatsFast 59 17 17 6 = (4326, 145334, 45528) := by decide +kernel
private theorem refit40_32_rank_0 : triRankChunk 43 17 17 6 60 0 0 = 55258 := by decide +kernel
private theorem refit40_32_rank : triRankFastB 43 59 17 17 6 = 55258 := by
  apply triRankFastB_of_chunk
  exact refit40_32_rank_0
private def cML_refit40_32_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_refit40_32_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81]
private theorem cMF_refit40_32_v : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_refit40_32_v : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_refit40_32_v : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_refit40_32_v := by decide +kernel
private theorem rl_refit40_32_v : buildRInf 6 84 200 1 = rIL_refit40_32_v := by decide +kernel
private theorem refit40_32_v_0 : pluckerChunk 59 17 17 6 76 6 9 cML_refit40_32_v rIL_refit40_32_v 84 26 67 0 0 = (53042, 567437) := by decide +kernel
private theorem refit40_32_v_1 : pluckerChunk 59 17 17 6 76 6 9 cML_refit40_32_v rIL_refit40_32_v 84 26 41 53042 567437 = (99348, 1856829) := by decide +kernel
private theorem refit40_32_v_2 : pluckerChunk 59 17 17 6 76 6 9 cML_refit40_32_v rIL_refit40_32_v 84 26 15 99348 1856829 = (102468, 2004806) := by decide +kernel
private theorem refit40_32_v_3 : pluckerChunk 59 17 17 6 76 6 9 cML_refit40_32_v rIL_refit40_32_v 84 15 0 102468 2004806 = (102468, 2004806) := by decide +kernel
private theorem refit40_32_v : pluckerUGFast 59 17 17 6 76 6 = (102468, 2004806) := by
  apply pluckerUGFast_of_chunk cMF_refit40_32_v root_refit40_32_v cm_refit40_32_v rl_refit40_32_v
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refit40_32_v_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refit40_32_v_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refit40_32_v_2]
  exact refit40_32_v_3
private def cML_refit40_32_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_refit40_32_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_refit40_32_u : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_refit40_32_u : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_refit40_32_u : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_refit40_32_u := by decide +kernel
private theorem rl_refit40_32_u : buildRInf 0 84 200 1 = rIL_refit40_32_u := by decide +kernel
private theorem refit40_32_u_0 : pluckerChunk 59 17 17 6 76 0 9 cML_refit40_32_u rIL_refit40_32_u 84 26 67 0 0 = (62104, 232448) := by decide +kernel
private theorem refit40_32_u_1 : pluckerChunk 59 17 17 6 76 0 9 cML_refit40_32_u rIL_refit40_32_u 84 26 41 62104 232448 = (130234, 1492977) := by decide +kernel
private theorem refit40_32_u_2 : pluckerChunk 59 17 17 6 76 0 9 cML_refit40_32_u rIL_refit40_32_u 84 26 15 130234 1492977 = (144994, 2080789) := by decide +kernel
private theorem refit40_32_u_3 : pluckerChunk 59 17 17 6 76 0 9 cML_refit40_32_u rIL_refit40_32_u 84 15 0 144994 2080789 = (144994, 2080789) := by decide +kernel
private theorem refit40_32_u : pluckerUGFast 59 17 17 6 76 0 = (144994, 2080789) := by
  apply pluckerUGFast_of_chunk cMF_refit40_32_u root_refit40_32_u cm_refit40_32_u rl_refit40_32_u
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refit40_32_u_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refit40_32_u_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refit40_32_u_2]
  exact refit40_32_u_3
theorem refit40_32_checked3101_3200 : proved 3101 3200 refit40_32 := by
  change skewCheck 3101 3200 100 0 ⟨43,59,17,17,6,6,251⟩ = true
  exact skewCheck_of_vals refit40_32_stats refit40_32_rank refit40_32_u refit40_32_v (by decide +kernel)

def refit40_33 : Device := ⟨⟨60,82,24,24,9,16,225⟩, 130, 0⟩
private theorem refit40_33_stats : triStatsFast 82 24 24 9 = (11360, 531560, 171005) := by decide +kernel
private theorem refit40_33_rank_0 : triRankChunk 60 24 24 9 70 13 0 = 179054 := by decide +kernel
private theorem refit40_33_rank_1 : triRankChunk 60 24 24 9 13 0 179054 = 201774 := by decide +kernel
private theorem refit40_33_rank : triRankFastB 60 82 24 24 9 = 201774 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, refit40_33_rank_0]
  exact refit40_33_rank_1
private def cML_refit40_33_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_refit40_33_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem cMF_refit40_33_v : cFastB 24 24 9 106 24 24 = 160 := by decide +kernel
private theorem root_refit40_33_v : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_refit40_33_v : buildCMid 24 24 9 106 (nmin (82 + 1) 24) 0 = cML_refit40_33_v := by decide +kernel
private theorem rl_refit40_33_v : buildRInf 16 160 200 1 = rIL_refit40_33_v := by decide +kernel
private theorem refit40_33_v_0 : pluckerChunk 82 24 24 9 106 16 12 cML_refit40_33_v rIL_refit40_33_v 160 26 104 0 0 = (92352, 1757921) := by decide +kernel
private theorem refit40_33_v_1 : pluckerChunk 82 24 24 9 106 16 12 cML_refit40_33_v rIL_refit40_33_v 160 26 78 92352 1757921 = (245154, 6796201) := by decide +kernel
private theorem refit40_33_v_2 : pluckerChunk 82 24 24 9 106 16 12 cML_refit40_33_v rIL_refit40_33_v 160 26 52 245154 6796201 = (291092, 9376271) := by decide +kernel
private theorem refit40_33_v_3 : pluckerChunk 82 24 24 9 106 16 12 cML_refit40_33_v rIL_refit40_33_v 160 26 26 291092 9376271 = (291151, 9380912) := by decide +kernel
private theorem refit40_33_v_4 : pluckerChunk 82 24 24 9 106 16 12 cML_refit40_33_v rIL_refit40_33_v 160 26 0 291151 9380912 = (291151, 9380912) := by decide +kernel
private theorem refit40_33_v : pluckerUGFast 82 24 24 9 106 16 = (291151, 9380912) := by
  apply pluckerUGFast_of_chunk cMF_refit40_33_v root_refit40_33_v cm_refit40_33_v rl_refit40_33_v
  rw [show 24 + 106 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, refit40_33_v_0]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, refit40_33_v_1]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, refit40_33_v_2]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, refit40_33_v_3]
  exact refit40_33_v_4
private def cML_refit40_33_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_refit40_33_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156]
private theorem cMF_refit40_33_u : cFastB 24 24 9 106 24 24 = 160 := by decide +kernel
private theorem root_refit40_33_u : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_refit40_33_u : buildCMid 24 24 9 106 (nmin (82 + 1) 24) 0 = cML_refit40_33_u := by decide +kernel
private theorem rl_refit40_33_u : buildRInf 0 160 200 1 = rIL_refit40_33_u := by decide +kernel
private theorem refit40_33_u_0 : pluckerChunk 82 24 24 9 106 0 12 cML_refit40_33_u rIL_refit40_33_u 160 26 104 0 0 = (119490, 349374) := by decide +kernel
private theorem refit40_33_u_1 : pluckerChunk 82 24 24 9 106 0 12 cML_refit40_33_u rIL_refit40_33_u 160 26 78 119490 349374 = (359411, 3390102) := by decide +kernel
private theorem refit40_33_u_2 : pluckerChunk 82 24 24 9 106 0 12 cML_refit40_33_u rIL_refit40_33_u 160 26 52 359411 3390102 = (496223, 8357350) := by decide +kernel
private theorem refit40_33_u_3 : pluckerChunk 82 24 24 9 106 0 12 cML_refit40_33_u rIL_refit40_33_u 160 26 26 496223 8357350 = (530661, 10372930) := by decide +kernel
private theorem refit40_33_u_4 : pluckerChunk 82 24 24 9 106 0 12 cML_refit40_33_u rIL_refit40_33_u 160 26 0 530661 10372930 = (530685, 10374846) := by decide +kernel
private theorem refit40_33_u : pluckerUGFast 82 24 24 9 106 0 = (530685, 10374846) := by
  apply pluckerUGFast_of_chunk cMF_refit40_33_u root_refit40_33_u cm_refit40_33_u rl_refit40_33_u
  rw [show 24 + 106 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, refit40_33_u_0]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, refit40_33_u_1]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, refit40_33_u_2]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, refit40_33_u_3]
  exact refit40_33_u_4
theorem refit40_33_checked3101_3200 : proved 3101 3200 refit40_33 := by
  change skewCheck 3101 3200 130 0 ⟨60,82,24,24,9,16,225⟩ = true
  exact skewCheck_of_vals refit40_33_stats refit40_33_rank refit40_33_u refit40_33_v (by decide +kernel)

def refit40_34 : Device := ⟨⟨144,197,59,59,24,83,481⟩, 499, 3⟩
private theorem refit40_34_stats : triStatsFast 197 59 59 24 = (151650, 17102400, 5711450) := by decide +kernel
private theorem refit40_34_rank_0 : triRankChunk 144 59 59 24 70 128 0 = 418511 := by decide +kernel
private theorem refit40_34_rank_1 : triRankChunk 144 59 59 24 70 58 418511 = 3715725 := by decide +kernel
private theorem refit40_34_rank_2 : triRankChunk 144 59 59 24 58 0 3715725 = 6372011 := by decide +kernel
private theorem refit40_34_rank : triRankFastB 144 197 59 59 24 = 6372011 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 70 + 128 by decide, triRankChunk_add, Nat.zero_add, refit40_34_rank_0]
  rw [show 128 = 70 + 58 by decide, triRankChunk_add, Nat.zero_add, refit40_34_rank_1]
  exact refit40_34_rank_2
private def cML_refit40_34_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 550, 575, 600, 624, 647, 669, 690, 710, 729, 747, 764, 780, 795, 809, 822, 834, 845, 855, 864, 872, 879, 885, 890, 894, 897, 899]
private def rIL_refit40_34_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_refit40_34_v : cFastB 59 59 24 256 59 59 = 900 := by decide +kernel
private theorem root_refit40_34_v : Nat.sqrt 900 = 30 := by decide +kernel
private theorem cm_refit40_34_v : buildCMid 59 59 24 256 (nmin (197 + 1) 59) 0 = cML_refit40_34_v := by decide +kernel
private theorem rl_refit40_34_v : buildRInf 83 900 200 1 = rIL_refit40_34_v := by decide +kernel
private theorem refit40_34_v_0 : pluckerChunk 197 59 59 24 256 83 30 cML_refit40_34_v rIL_refit40_34_v 900 26 289 0 0 = (177863, 15267944) := by decide +kernel
private theorem refit40_34_v_1 : pluckerChunk 197 59 59 24 256 83 30 cML_refit40_34_v rIL_refit40_34_v 900 26 263 177863 15267944 = (1159799, 102172024) := by decide +kernel
private theorem refit40_34_v_2 : pluckerChunk 197 59 59 24 256 83 30 cML_refit40_34_v rIL_refit40_34_v 900 26 237 1159799 102172024 = (2782936, 260381485) := by decide +kernel
private theorem refit40_34_v_3 : pluckerChunk 197 59 59 24 256 83 30 cML_refit40_34_v rIL_refit40_34_v 900 26 211 2782936 260381485 = (3861468, 392175069) := by decide +kernel
private theorem refit40_34_v_4 : pluckerChunk 197 59 59 24 256 83 30 cML_refit40_34_v rIL_refit40_34_v 900 26 185 3861468 392175069 = (4335696, 462316820) := by decide +kernel
private theorem refit40_34_v_5 : pluckerChunk 197 59 59 24 256 83 30 cML_refit40_34_v rIL_refit40_34_v 900 26 159 4335696 462316820 = (4384197, 470670898) := by decide +kernel
private theorem refit40_34_v_6 : pluckerChunk 197 59 59 24 256 83 30 cML_refit40_34_v rIL_refit40_34_v 900 26 133 4384197 470670898 = (4384197, 470670898) := by decide +kernel
private theorem refit40_34_v_7 : pluckerChunk 197 59 59 24 256 83 30 cML_refit40_34_v rIL_refit40_34_v 900 26 107 4384197 470670898 = (4384197, 470670898) := by decide +kernel
private theorem refit40_34_v_8 : pluckerChunk 197 59 59 24 256 83 30 cML_refit40_34_v rIL_refit40_34_v 900 26 81 4384197 470670898 = (4384197, 470670898) := by decide +kernel
private theorem refit40_34_v_9 : pluckerChunk 197 59 59 24 256 83 30 cML_refit40_34_v rIL_refit40_34_v 900 26 55 4384197 470670898 = (4384197, 470670898) := by decide +kernel
private theorem refit40_34_v_10 : pluckerChunk 197 59 59 24 256 83 30 cML_refit40_34_v rIL_refit40_34_v 900 26 29 4384197 470670898 = (4384197, 470670898) := by decide +kernel
private theorem refit40_34_v_11 : pluckerChunk 197 59 59 24 256 83 30 cML_refit40_34_v rIL_refit40_34_v 900 26 3 4384197 470670898 = (4384197, 470670898) := by decide +kernel
private theorem refit40_34_v_12 : pluckerChunk 197 59 59 24 256 83 30 cML_refit40_34_v rIL_refit40_34_v 900 3 0 4384197 470670898 = (4384197, 470670898) := by decide +kernel
private theorem refit40_34_v : pluckerUGFast 197 59 59 24 256 83 = (4384197, 470670898) := by
  apply pluckerUGFast_of_chunk cMF_refit40_34_v root_refit40_34_v cm_refit40_34_v rl_refit40_34_v
  rw [show 59 + 256 = 26 + 289 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_v_0]
  rw [show 289 = 26 + 263 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_v_1]
  rw [show 263 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_v_2]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_v_3]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_v_4]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_v_5]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_v_6]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_v_7]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_v_8]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_v_9]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_v_10]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_v_11]
  exact refit40_34_v_12
private def cML_refit40_34_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 550, 575, 600, 624, 647, 669, 690, 710, 729, 747, 764, 780, 795, 809, 822, 834, 845, 855, 864, 872, 879, 885, 890, 894, 897, 899]
private def rIL_refit40_34_u : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882]
private theorem cMF_refit40_34_u : cFastB 59 59 24 256 59 59 = 900 := by decide +kernel
private theorem root_refit40_34_u : Nat.sqrt 900 = 30 := by decide +kernel
private theorem cm_refit40_34_u : buildCMid 59 59 24 256 (nmin (197 + 1) 59) 0 = cML_refit40_34_u := by decide +kernel
private theorem rl_refit40_34_u : buildRInf 3 900 200 1 = rIL_refit40_34_u := by decide +kernel
private theorem refit40_34_u_0 : pluckerChunk 197 59 59 24 256 3 30 cML_refit40_34_u rIL_refit40_34_u 900 26 289 0 0 = (316183, 1843064) := by decide +kernel
private theorem refit40_34_u_1 : pluckerChunk 197 59 59 24 256 3 30 cML_refit40_34_u rIL_refit40_34_u 900 26 263 316183 1843064 = (2179813, 17517867) := by decide +kernel
private theorem refit40_34_u_2 : pluckerChunk 197 59 59 24 256 3 30 cML_refit40_34_u rIL_refit40_34_u 900 26 237 2179813 17517867 = (5693373, 67806020) := by decide +kernel
private theorem refit40_34_u_3 : pluckerChunk 197 59 59 24 256 3 30 cML_refit40_34_u rIL_refit40_34_u 900 26 211 5693373 67806020 = (8877384, 170036781) := by decide +kernel
private theorem refit40_34_u_4 : pluckerChunk 197 59 59 24 256 3 30 cML_refit40_34_u rIL_refit40_34_u 900 26 185 8877384 170036781 = (11477063, 317672646) := by decide +kernel
private theorem refit40_34_u_5 : pluckerChunk 197 59 59 24 256 3 30 cML_refit40_34_u rIL_refit40_34_u 900 26 159 11477063 317672646 = (13468377, 482156472) := by decide +kernel
private theorem refit40_34_u_6 : pluckerChunk 197 59 59 24 256 3 30 cML_refit40_34_u rIL_refit40_34_u 900 26 133 13468377 482156472 = (14851291, 631854826) := by decide +kernel
private theorem refit40_34_u_7 : pluckerChunk 197 59 59 24 256 3 30 cML_refit40_34_u rIL_refit40_34_u 900 26 107 14851291 631854826 = (15627711, 735412204) := by decide +kernel
private theorem refit40_34_u_8 : pluckerChunk 197 59 59 24 256 3 30 cML_refit40_34_u rIL_refit40_34_u 900 26 81 15627711 735412204 = (15878104, 774842863) := by decide +kernel
private theorem refit40_34_u_9 : pluckerChunk 197 59 59 24 256 3 30 cML_refit40_34_u rIL_refit40_34_u 900 26 55 15878104 774842863 = (15890081, 777000731) := by decide +kernel
private theorem refit40_34_u_10 : pluckerChunk 197 59 59 24 256 3 30 cML_refit40_34_u rIL_refit40_34_u 900 26 29 15890081 777000731 = (15890081, 777000731) := by decide +kernel
private theorem refit40_34_u_11 : pluckerChunk 197 59 59 24 256 3 30 cML_refit40_34_u rIL_refit40_34_u 900 26 3 15890081 777000731 = (15890081, 777000731) := by decide +kernel
private theorem refit40_34_u_12 : pluckerChunk 197 59 59 24 256 3 30 cML_refit40_34_u rIL_refit40_34_u 900 3 0 15890081 777000731 = (15890081, 777000731) := by decide +kernel
private theorem refit40_34_u : pluckerUGFast 197 59 59 24 256 3 = (15890081, 777000731) := by
  apply pluckerUGFast_of_chunk cMF_refit40_34_u root_refit40_34_u cm_refit40_34_u rl_refit40_34_u
  rw [show 59 + 256 = 26 + 289 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_u_0]
  rw [show 289 = 26 + 263 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_u_1]
  rw [show 263 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_u_2]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_u_3]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_u_4]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_u_5]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_u_6]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_u_7]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_u_8]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_u_9]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_u_10]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, refit40_34_u_11]
  exact refit40_34_u_12
theorem refit40_34_checked3101_3200 : proved 3101 3200 refit40_34 := by
  change skewCheck 3101 3200 499 3 ⟨144,197,59,59,24,83,481⟩ = true
  exact skewCheck_of_vals refit40_34_stats refit40_34_rank refit40_34_u refit40_34_v (by decide +kernel)

def refit40_35 : Device := ⟨⟨150,205,61,61,26,42,128⟩, 392, 2⟩
private theorem refit40_35_stats : triStatsFast 205 61 61 26 = (170586, 20004570, 6681690) := by decide +kernel
private theorem refit40_35_rank_0 : triRankChunk 150 61 61 26 70 136 0 = 429021 := by decide +kernel
private theorem refit40_35_rank_1 : triRankChunk 150 61 61 26 70 66 429021 = 3871437 := by decide +kernel
private theorem refit40_35_rank_2 : triRankChunk 150 61 61 26 66 0 3871437 = 7481607 := by decide +kernel
private theorem refit40_35_rank : triRankFastB 150 205 61 61 26 = 7481607 := by
  apply triRankFastB_of_chunk
  rw [show 205 + 1 = 70 + 136 by decide, triRankChunk_add, Nat.zero_add, refit40_35_rank_0]
  rw [show 136 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, refit40_35_rank_1]
  exact refit40_35_rank_2
private def cML_refit40_35_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 647, 672, 696, 719, 741, 762, 782, 801, 819, 836, 852, 867, 881, 894, 906, 917, 927, 936, 944, 951, 957, 962, 966, 969, 971]
private def rIL_refit40_35_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_refit40_35_v : cFastB 61 61 26 266 61 61 = 972 := by decide +kernel
private theorem root_refit40_35_v : Nat.sqrt 972 = 31 := by decide +kernel
private theorem cm_refit40_35_v : buildCMid 61 61 26 266 (nmin (205 + 1) 61) 0 = cML_refit40_35_v := by decide +kernel
private theorem rl_refit40_35_v : buildRInf 42 972 200 1 = rIL_refit40_35_v := by decide +kernel
private theorem refit40_35_v_0 : pluckerChunk 205 61 61 26 266 42 31 cML_refit40_35_v rIL_refit40_35_v 972 26 301 0 0 = (262584, 11772228) := by decide +kernel
private theorem refit40_35_v_1 : pluckerChunk 205 61 61 26 266 42 31 cML_refit40_35_v rIL_refit40_35_v 972 26 275 262584 11772228 = (1784988, 83981787) := by decide +kernel
private theorem refit40_35_v_2 : pluckerChunk 205 61 61 26 266 42 31 cML_refit40_35_v rIL_refit40_35_v 972 26 249 1784988 83981787 = (4697227, 244865016) := by decide +kernel
private theorem refit40_35_v_3 : pluckerChunk 205 61 61 26 266 42 31 cML_refit40_35_v rIL_refit40_35_v 972 26 223 4697227 244865016 = (7123105, 437543190) := by decide +kernel
private theorem refit40_35_v_4 : pluckerChunk 205 61 61 26 266 42 31 cML_refit40_35_v rIL_refit40_35_v 972 26 197 7123105 437543190 = (8891911, 623967012) := by decide +kernel
private theorem refit40_35_v_5 : pluckerChunk 205 61 61 26 266 42 31 cML_refit40_35_v rIL_refit40_35_v 972 26 171 8891911 623967012 = (10003645, 769968738) := by decide +kernel
private theorem refit40_35_v_6 : pluckerChunk 205 61 61 26 266 42 31 cML_refit40_35_v rIL_refit40_35_v 972 26 145 10003645 769968738 = (10466452, 842651683) := by decide +kernel
private theorem refit40_35_v_7 : pluckerChunk 205 61 61 26 266 42 31 cML_refit40_35_v rIL_refit40_35_v 972 26 119 10466452 842651683 = (10505296, 849705457) := by decide +kernel
private theorem refit40_35_v_8 : pluckerChunk 205 61 61 26 266 42 31 cML_refit40_35_v rIL_refit40_35_v 972 26 93 10505296 849705457 = (10505296, 849705457) := by decide +kernel
private theorem refit40_35_v_9 : pluckerChunk 205 61 61 26 266 42 31 cML_refit40_35_v rIL_refit40_35_v 972 26 67 10505296 849705457 = (10505296, 849705457) := by decide +kernel
private theorem refit40_35_v_10 : pluckerChunk 205 61 61 26 266 42 31 cML_refit40_35_v rIL_refit40_35_v 972 26 41 10505296 849705457 = (10505296, 849705457) := by decide +kernel
private theorem refit40_35_v_11 : pluckerChunk 205 61 61 26 266 42 31 cML_refit40_35_v rIL_refit40_35_v 972 26 15 10505296 849705457 = (10505296, 849705457) := by decide +kernel
private theorem refit40_35_v_12 : pluckerChunk 205 61 61 26 266 42 31 cML_refit40_35_v rIL_refit40_35_v 972 15 0 10505296 849705457 = (10505296, 849705457) := by decide +kernel
private theorem refit40_35_v : pluckerUGFast 205 61 61 26 266 42 = (10505296, 849705457) := by
  apply pluckerUGFast_of_chunk cMF_refit40_35_v root_refit40_35_v cm_refit40_35_v rl_refit40_35_v
  rw [show 61 + 266 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_v_0]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_v_1]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_v_2]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_v_3]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_v_4]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_v_5]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_v_6]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_v_7]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_v_8]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_v_9]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_v_10]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_v_11]
  exact refit40_35_v_12
private def cML_refit40_35_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 647, 672, 696, 719, 741, 762, 782, 801, 819, 836, 852, 867, 881, 894, 906, 917, 927, 936, 944, 951, 957, 962, 966, 969, 971]
private def rIL_refit40_35_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952]
private theorem cMF_refit40_35_u : cFastB 61 61 26 266 61 61 = 972 := by decide +kernel
private theorem root_refit40_35_u : Nat.sqrt 972 = 31 := by decide +kernel
private theorem cm_refit40_35_u : buildCMid 61 61 26 266 (nmin (205 + 1) 61) 0 = cML_refit40_35_u := by decide +kernel
private theorem rl_refit40_35_u : buildRInf 2 972 200 1 = rIL_refit40_35_u := by decide +kernel
private theorem refit40_35_u_0 : pluckerChunk 205 61 61 26 266 2 31 cML_refit40_35_u rIL_refit40_35_u 972 26 301 0 0 = (331744, 1601788) := by decide +kernel
private theorem refit40_35_u_1 : pluckerChunk 205 61 61 26 266 2 31 cML_refit40_35_u rIL_refit40_35_u 972 26 275 331744 1601788 = (2295108, 16137627) := by decide +kernel
private theorem refit40_35_u_2 : pluckerChunk 205 61 61 26 266 2 31 cML_refit40_35_u rIL_refit40_35_u 972 26 249 2295108 16137627 = (6241733, 64868352) := by decide +kernel
private theorem refit40_35_u_3 : pluckerChunk 205 61 61 26 266 2 31 cML_refit40_35_u rIL_refit40_35_u 972 26 223 6241733 64868352 = (9961224, 169293130) := by decide +kernel
private theorem refit40_35_u_4 : pluckerChunk 205 61 61 26 266 2 31 cML_refit40_35_u rIL_refit40_35_u 972 26 197 9961224 169293130 = (13071916, 330453088) := by decide +kernel
private theorem refit40_35_u_5 : pluckerChunk 205 61 61 26 266 2 31 cML_refit40_35_u rIL_refit40_35_u 972 26 171 13071916 330453088 = (15526290, 520926072) := by decide +kernel
private theorem refit40_35_u_6 : pluckerChunk 205 61 61 26 266 2 31 cML_refit40_35_u rIL_refit40_35_u 972 26 145 15526290 520926072 = (17323592, 706626496) := by decide +kernel
private theorem refit40_35_u_7 : pluckerChunk 205 61 61 26 266 2 31 cML_refit40_35_u rIL_refit40_35_u 972 26 119 17323592 706626496 = (18463860, 853392050) := by decide +kernel
private theorem refit40_35_u_8 : pluckerChunk 205 61 61 26 266 2 31 cML_refit40_35_u rIL_refit40_35_u 972 26 93 18463860 853392050 = (18977295, 932079799) := by decide +kernel
private theorem refit40_35_u_9 : pluckerChunk 205 61 61 26 266 2 31 cML_refit40_35_u rIL_refit40_35_u 972 26 67 18977295 932079799 = (19065526, 947638634) := by decide +kernel
private theorem refit40_35_u_10 : pluckerChunk 205 61 61 26 266 2 31 cML_refit40_35_u rIL_refit40_35_u 972 26 41 19065526 947638634 = (19065526, 947638634) := by decide +kernel
private theorem refit40_35_u_11 : pluckerChunk 205 61 61 26 266 2 31 cML_refit40_35_u rIL_refit40_35_u 972 26 15 19065526 947638634 = (19065526, 947638634) := by decide +kernel
private theorem refit40_35_u_12 : pluckerChunk 205 61 61 26 266 2 31 cML_refit40_35_u rIL_refit40_35_u 972 15 0 19065526 947638634 = (19065526, 947638634) := by decide +kernel
private theorem refit40_35_u : pluckerUGFast 205 61 61 26 266 2 = (19065526, 947638634) := by
  apply pluckerUGFast_of_chunk cMF_refit40_35_u root_refit40_35_u cm_refit40_35_u rl_refit40_35_u
  rw [show 61 + 266 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_u_0]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_u_1]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_u_2]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_u_3]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_u_4]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_u_5]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_u_6]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_u_7]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_u_8]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_u_9]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_u_10]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refit40_35_u_11]
  exact refit40_35_u_12
theorem refit40_35_checked3101_3200 : proved 3101 3200 refit40_35 := by
  change skewCheck 3101 3200 392 2 ⟨150,205,61,61,26,42,128⟩ = true
  exact skewCheck_of_vals refit40_35_stats refit40_35_rank refit40_35_u refit40_35_v (by decide +kernel)


end Koala7039.Projection.Cases
