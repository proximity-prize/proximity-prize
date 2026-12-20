import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows16
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refit40_113 : Device := ⟨⟨31,42,12,12,4,0,93⟩, 85, 0⟩
private theorem refit40_113_stats : triStatsFast 42 12 12 4 = (1665, 39765, 12190) := by decide +kernel
private theorem refit40_113_rank_0 : triRankChunk 31 12 12 4 43 0 0 = 15730 := by decide +kernel
private theorem refit40_113_rank : triRankFastB 31 42 12 12 4 = 15730 := by
  apply triRankFastB_of_chunk
  exact refit40_113_rank_0
private def cML_refit40_113_v : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_refit40_113_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_refit40_113_v : cFastB 12 12 4 54 12 12 = 45 := by decide +kernel
private theorem root_refit40_113_v : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_refit40_113_v : buildCMid 12 12 4 54 (nmin (42 + 1) 12) 0 = cML_refit40_113_v := by decide +kernel
private theorem rl_refit40_113_v : buildRInf 0 45 200 1 = rIL_refit40_113_v := by decide +kernel
private theorem refit40_113_v_0 : pluckerChunk 42 12 12 4 54 0 6 cML_refit40_113_v rIL_refit40_113_v 45 26 40 0 0 = (26493, 135438) := by decide +kernel
private theorem refit40_113_v_1 : pluckerChunk 42 12 12 4 54 0 6 cML_refit40_113_v rIL_refit40_113_v 45 26 14 26493 135438 = (39645, 414183) := by decide +kernel
private theorem refit40_113_v_2 : pluckerChunk 42 12 12 4 54 0 6 cML_refit40_113_v rIL_refit40_113_v 45 14 0 39645 414183 = (39660, 414787) := by decide +kernel
private theorem refit40_113_v : pluckerUGFast 42 12 12 4 54 0 = (39660, 414787) := by
  apply pluckerUGFast_of_chunk cMF_refit40_113_v root_refit40_113_v cm_refit40_113_v rl_refit40_113_v
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refit40_113_v_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refit40_113_v_1]
  exact refit40_113_v_2
theorem refit40_113_checked3101_3200 : proved 3101 3200 refit40_113 := by
  change skewCheck 3101 3200 85 0 ⟨31,42,12,12,4,0,93⟩ = true
  exact skewCheck_of_vals refit40_113_stats refit40_113_rank refit40_113_v refit40_113_v (by decide +kernel)

def refit40_114 : Device := ⟨⟨51,70,20,20,7,3,69⟩, 257, 2⟩
private theorem refit40_114_stats : triStatsFast 70 20 20 7 = (6832, 272076, 84700) := by decide +kernel
private theorem refit40_114_rank_0 : triRankChunk 51 20 20 7 70 1 0 = 103241 := by decide +kernel
private theorem refit40_114_rank_1 : triRankChunk 51 20 20 7 1 0 103241 = 103292 := by decide +kernel
private theorem refit40_114_rank : triRankFastB 51 70 20 20 7 = 103292 := by
  apply triRankFastB_of_chunk
  rw [show 70 + 1 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, refit40_114_rank_0]
  exact refit40_114_rank_1
private def cML_refit40_114_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refit40_114_v : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103]
private theorem cMF_refit40_114_v : cFastB 20 20 7 90 20 20 = 112 := by decide +kernel
private theorem root_refit40_114_v : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refit40_114_v : buildCMid 20 20 7 90 (nmin (70 + 1) 20) 0 = cML_refit40_114_v := by decide +kernel
private theorem rl_refit40_114_v : buildRInf 3 112 200 1 = rIL_refit40_114_v := by decide +kernel
private theorem refit40_114_v_0 : pluckerChunk 70 20 20 7 90 3 10 cML_refit40_114_v rIL_refit40_114_v 112 26 84 0 0 = (83057, 550462) := by decide +kernel
private theorem refit40_114_v_1 : pluckerChunk 70 20 20 7 90 3 10 cML_refit40_114_v rIL_refit40_114_v 112 26 58 83057 550462 = (192870, 2953318) := by decide +kernel
private theorem refit40_114_v_2 : pluckerChunk 70 20 20 7 90 3 10 cML_refit40_114_v rIL_refit40_114_v 112 26 32 192870 2953318 = (227823, 4527008) := by decide +kernel
private theorem refit40_114_v_3 : pluckerChunk 70 20 20 7 90 3 10 cML_refit40_114_v rIL_refit40_114_v 112 26 6 227823 4527008 = (228019, 4539779) := by decide +kernel
private theorem refit40_114_v_4 : pluckerChunk 70 20 20 7 90 3 10 cML_refit40_114_v rIL_refit40_114_v 112 6 0 228019 4539779 = (228019, 4539779) := by decide +kernel
private theorem refit40_114_v : pluckerUGFast 70 20 20 7 90 3 = (228019, 4539779) := by
  apply pluckerUGFast_of_chunk cMF_refit40_114_v root_refit40_114_v cm_refit40_114_v rl_refit40_114_v
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, refit40_114_v_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, refit40_114_v_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, refit40_114_v_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, refit40_114_v_3]
  exact refit40_114_v_4
private def cML_refit40_114_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refit40_114_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem cMF_refit40_114_u : cFastB 20 20 7 90 20 20 = 112 := by decide +kernel
private theorem root_refit40_114_u : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refit40_114_u : buildCMid 20 20 7 90 (nmin (70 + 1) 20) 0 = cML_refit40_114_u := by decide +kernel
private theorem rl_refit40_114_u : buildRInf 2 112 200 1 = rIL_refit40_114_u := by decide +kernel
private theorem refit40_114_u_0 : pluckerChunk 70 20 20 7 90 2 10 cML_refit40_114_u rIL_refit40_114_u 112 26 84 0 0 = (84686, 469176) := by decide +kernel
private theorem refit40_114_u_1 : pluckerChunk 70 20 20 7 90 2 10 cML_refit40_114_u rIL_refit40_114_u 112 26 58 84686 469176 = (199614, 2788161) := by decide +kernel
private theorem refit40_114_u_2 : pluckerChunk 70 20 20 7 90 2 10 cML_refit40_114_u rIL_refit40_114_u 112 26 32 199614 2788161 = (239503, 4526989) := by decide +kernel
private theorem refit40_114_u_3 : pluckerChunk 70 20 20 7 90 2 10 cML_refit40_114_u rIL_refit40_114_u 112 26 6 239503 4526989 = (240073, 4563012) := by decide +kernel
private theorem refit40_114_u_4 : pluckerChunk 70 20 20 7 90 2 10 cML_refit40_114_u rIL_refit40_114_u 112 6 0 240073 4563012 = (240073, 4563012) := by decide +kernel
private theorem refit40_114_u : pluckerUGFast 70 20 20 7 90 2 = (240073, 4563012) := by
  apply pluckerUGFast_of_chunk cMF_refit40_114_u root_refit40_114_u cm_refit40_114_u rl_refit40_114_u
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, refit40_114_u_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, refit40_114_u_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, refit40_114_u_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, refit40_114_u_3]
  exact refit40_114_u_4
theorem refit40_114_checked3101_3200 : proved 3101 3200 refit40_114 := by
  change skewCheck 3101 3200 257 2 ⟨51,70,20,20,7,3,69⟩ = true
  exact skewCheck_of_vals refit40_114_stats refit40_114_rank refit40_114_u refit40_114_v (by decide +kernel)

def refit40_115 : Device := ⟨⟨52,71,21,21,8,9,209⟩, 85, 0⟩
private theorem refit40_115_stats : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem refit40_115_rank_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem refit40_115_rank_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
private theorem refit40_115_rank : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, refit40_115_rank_0]
  exact refit40_115_rank_1
private def cML_refit40_115_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_refit40_115_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121]
private theorem cMF_refit40_115_v : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_refit40_115_v : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_refit40_115_v : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_refit40_115_v := by decide +kernel
private theorem rl_refit40_115_v : buildRInf 9 126 200 1 = rIL_refit40_115_v := by decide +kernel
private theorem refit40_115_v_0 : pluckerChunk 71 21 21 8 92 9 11 cML_refit40_115_v rIL_refit40_115_v 126 26 87 0 0 = (79624, 1000668) := by decide +kernel
private theorem refit40_115_v_1 : pluckerChunk 71 21 21 8 92 9 11 cML_refit40_115_v rIL_refit40_115_v 126 26 61 79624 1000668 = (183442, 3932077) := by decide +kernel
private theorem refit40_115_v_2 : pluckerChunk 71 21 21 8 92 9 11 cML_refit40_115_v rIL_refit40_115_v 126 26 35 183442 3932077 = (206060, 5063397) := by decide +kernel
private theorem refit40_115_v_3 : pluckerChunk 71 21 21 8 92 9 11 cML_refit40_115_v rIL_refit40_115_v 126 26 9 206060 5063397 = (206060, 5063397) := by decide +kernel
private theorem refit40_115_v_4 : pluckerChunk 71 21 21 8 92 9 11 cML_refit40_115_v rIL_refit40_115_v 126 9 0 206060 5063397 = (206060, 5063397) := by decide +kernel
private theorem refit40_115_v : pluckerUGFast 71 21 21 8 92 9 = (206060, 5063397) := by
  apply pluckerUGFast_of_chunk cMF_refit40_115_v root_refit40_115_v cm_refit40_115_v rl_refit40_115_v
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, refit40_115_v_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, refit40_115_v_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, refit40_115_v_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, refit40_115_v_3]
  exact refit40_115_v_4
private def cML_refit40_115_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_refit40_115_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_refit40_115_u : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_refit40_115_u : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_refit40_115_u : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_refit40_115_u := by decide +kernel
private theorem rl_refit40_115_u : buildRInf 0 126 200 1 = rIL_refit40_115_u := by decide +kernel
private theorem refit40_115_u_0 : pluckerChunk 71 21 21 8 92 0 11 cML_refit40_115_u rIL_refit40_115_u 126 26 87 0 0 = (94516, 294947) := by decide +kernel
private theorem refit40_115_u_1 : pluckerChunk 71 21 21 8 92 0 11 cML_refit40_115_u rIL_refit40_115_u 126 26 61 94516 294947 = (243598, 2520412) := by decide +kernel
private theorem refit40_115_u_2 : pluckerChunk 71 21 21 8 92 0 11 cML_refit40_115_u rIL_refit40_115_u 126 26 35 243598 2520412 = (309172, 5050697) := by decide +kernel
private theorem refit40_115_u_3 : pluckerChunk 71 21 21 8 92 0 11 cML_refit40_115_u rIL_refit40_115_u 126 26 9 309172 5050697 = (313918, 5326452) := by decide +kernel
private theorem refit40_115_u_4 : pluckerChunk 71 21 21 8 92 0 11 cML_refit40_115_u rIL_refit40_115_u 126 9 0 313918 5326452 = (313918, 5326452) := by decide +kernel
private theorem refit40_115_u : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk cMF_refit40_115_u root_refit40_115_u cm_refit40_115_u rl_refit40_115_u
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, refit40_115_u_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, refit40_115_u_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, refit40_115_u_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, refit40_115_u_3]
  exact refit40_115_u_4
theorem refit40_115_checked3101_3200 : proved 3101 3200 refit40_115 := by
  change skewCheck 3101 3200 85 0 ⟨52,71,21,21,8,9,209⟩ = true
  exact skewCheck_of_vals refit40_115_stats refit40_115_rank refit40_115_u refit40_115_v (by decide +kernel)

def refit40_116 : Device := ⟨⟨50,69,19,19,6,6,199⟩, 257, 2⟩
private theorem refit40_116_stats : triStatsFast 69 19 19 6 = (5929, 231721, 68740) := by decide +kernel
private theorem refit40_116_rank_0 : triRankChunk 50 19 19 6 70 0 0 = 87906 := by decide +kernel
private theorem refit40_116_rank : triRankFastB 50 69 19 19 6 = 87906 := by
  apply triRankFastB_of_chunk
  exact refit40_116_rank_0
private def cML_refit40_116_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 83, 88, 92, 95, 97]
private def rIL_refit40_116_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem cMF_refit40_116_v : cFastB 19 19 6 88 19 19 = 98 := by decide +kernel
private theorem root_refit40_116_v : Nat.sqrt 98 = 9 := by decide +kernel
private theorem cm_refit40_116_v : buildCMid 19 19 6 88 (nmin (69 + 1) 19) 0 = cML_refit40_116_v := by decide +kernel
private theorem rl_refit40_116_v : buildRInf 6 98 200 1 = rIL_refit40_116_v := by decide +kernel
private theorem refit40_116_v_0 : pluckerChunk 69 19 19 6 88 6 9 cML_refit40_116_v rIL_refit40_116_v 98 26 81 0 0 = (71246, 725579) := by decide +kernel
private theorem refit40_116_v_1 : pluckerChunk 69 19 19 6 88 6 9 cML_refit40_116_v rIL_refit40_116_v 98 26 55 71246 725579 = (152444, 2921474) := by decide +kernel
private theorem refit40_116_v_2 : pluckerChunk 69 19 19 6 88 6 9 cML_refit40_116_v rIL_refit40_116_v 98 26 29 152444 2921474 = (170311, 3793114) := by decide +kernel
private theorem refit40_116_v_3 : pluckerChunk 69 19 19 6 88 6 9 cML_refit40_116_v rIL_refit40_116_v 98 26 3 170311 3793114 = (170311, 3793114) := by decide +kernel
private theorem refit40_116_v_4 : pluckerChunk 69 19 19 6 88 6 9 cML_refit40_116_v rIL_refit40_116_v 98 3 0 170311 3793114 = (170311, 3793114) := by decide +kernel
private theorem refit40_116_v : pluckerUGFast 69 19 19 6 88 6 = (170311, 3793114) := by
  apply pluckerUGFast_of_chunk cMF_refit40_116_v root_refit40_116_v cm_refit40_116_v rl_refit40_116_v
  rw [show 19 + 88 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, refit40_116_v_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, refit40_116_v_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, refit40_116_v_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, refit40_116_v_3]
  exact refit40_116_v_4
private def cML_refit40_116_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 83, 88, 92, 95, 97]
private def rIL_refit40_116_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91]
private theorem cMF_refit40_116_u : cFastB 19 19 6 88 19 19 = 98 := by decide +kernel
private theorem root_refit40_116_u : Nat.sqrt 98 = 9 := by decide +kernel
private theorem cm_refit40_116_u : buildCMid 19 19 6 88 (nmin (69 + 1) 19) 0 = cML_refit40_116_u := by decide +kernel
private theorem rl_refit40_116_u : buildRInf 2 98 200 1 = rIL_refit40_116_u := by decide +kernel
private theorem refit40_116_u_0 : pluckerChunk 69 19 19 6 88 2 9 cML_refit40_116_u rIL_refit40_116_u 98 26 81 0 0 = (77291, 451919) := by decide +kernel
private theorem refit40_116_u_1 : pluckerChunk 69 19 19 6 88 2 9 cML_refit40_116_u rIL_refit40_116_u 98 26 55 77291 451919 = (173302, 2505799) := by decide +kernel
private theorem refit40_116_u_2 : pluckerChunk 69 19 19 6 88 2 9 cML_refit40_116_u rIL_refit40_116_u 98 26 29 173302 2505799 = (203829, 3864103) := by decide +kernel
private theorem refit40_116_u_3 : pluckerChunk 69 19 19 6 88 2 9 cML_refit40_116_u rIL_refit40_116_u 98 26 3 203829 3864103 = (203995, 3874803) := by decide +kernel
private theorem refit40_116_u_4 : pluckerChunk 69 19 19 6 88 2 9 cML_refit40_116_u rIL_refit40_116_u 98 3 0 203995 3874803 = (203995, 3874803) := by decide +kernel
private theorem refit40_116_u : pluckerUGFast 69 19 19 6 88 2 = (203995, 3874803) := by
  apply pluckerUGFast_of_chunk cMF_refit40_116_u root_refit40_116_u cm_refit40_116_u rl_refit40_116_u
  rw [show 19 + 88 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, refit40_116_u_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, refit40_116_u_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, refit40_116_u_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, refit40_116_u_3]
  exact refit40_116_u_4
theorem refit40_116_checked3101_3200 : proved 3101 3200 refit40_116 := by
  change skewCheck 3101 3200 257 2 ⟨50,69,19,19,6,6,199⟩ = true
  exact skewCheck_of_vals refit40_116_stats refit40_116_rank refit40_116_u refit40_116_v (by decide +kernel)


end Koala7039.Projection.Cases
