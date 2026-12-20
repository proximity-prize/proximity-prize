import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part12
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats78_25_25_11 : triStatsFast 78 25 25 11 = (11970, 538890, 190936) := by decide +kernel

private theorem projectionRank57_78_25_25_11_0 : triRankChunk 57 25 25 11 70 9 0 = 190139 := by decide +kernel
private theorem projectionRank57_78_25_25_11_1 : triRankChunk 57 25 25 11 9 0 190139 = 198554 := by decide +kernel
theorem projectionRank57_78_25_25_11 : triRankFastB 57 78 25 25 11 = 198554 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, projectionRank57_78_25_25_11_0]
  exact projectionRank57_78_25_25_11_1
private def cML_projectionUG78_25_25_11_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_projectionUG78_25_25_11_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169]
private theorem cMF_projectionUG78_25_25_11_0 : cFastB 25 25 11 103 25 25 = 180 := by decide +kernel
private theorem root_projectionUG78_25_25_11_0 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_projectionUG78_25_25_11_0 : buildCMid 25 25 11 103 (nmin (78 + 1) 25) 0 = cML_projectionUG78_25_25_11_0 := by decide +kernel
private theorem rl_projectionUG78_25_25_11_0 : buildRInf 0 180 200 1 = rIL_projectionUG78_25_25_11_0 := by decide +kernel
private theorem projectionUG78_25_25_11_0_0 : pluckerChunk 78 25 25 11 103 0 13 cML_projectionUG78_25_25_11_0 rIL_projectionUG78_25_25_11_0 180 26 102 0 0 = (115419, 330157) := by decide +kernel
private theorem projectionUG78_25_25_11_0_1 : pluckerChunk 78 25 25 11 103 0 13 cML_projectionUG78_25_25_11_0 rIL_projectionUG78_25_25_11_0 180 26 76 115419 330157 = (369578, 3268555) := by decide +kernel
private theorem projectionUG78_25_25_11_0_2 : pluckerChunk 78 25 25 11 103 0 13 cML_projectionUG78_25_25_11_0 rIL_projectionUG78_25_25_11_0 180 26 50 369578 3268555 = (509536, 8105023) := by decide +kernel
private theorem projectionUG78_25_25_11_0_3 : pluckerChunk 78 25 25 11 103 0 13 cML_projectionUG78_25_25_11_0 rIL_projectionUG78_25_25_11_0 180 26 24 509536 8105023 = (538825, 9748424) := by decide +kernel
private theorem projectionUG78_25_25_11_0_4 : pluckerChunk 78 25 25 11 103 0 13 cML_projectionUG78_25_25_11_0 rIL_projectionUG78_25_25_11_0 180 24 0 538825 9748424 = (538825, 9748424) := by decide +kernel
theorem projectionUG78_25_25_11_0 : pluckerUGFast 78 25 25 11 103 0 = (538825, 9748424) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG78_25_25_11_0 root_projectionUG78_25_25_11_0 cm_projectionUG78_25_25_11_0 rl_projectionUG78_25_25_11_0
  rw [show 25 + 103 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_25_25_11_0_0]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_25_25_11_0_1]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_25_25_11_0_2]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_25_25_11_0_3]
  exact projectionUG78_25_25_11_0_4
private def cML_projectionUG78_25_25_11_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_projectionUG78_25_25_11_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem cMF_projectionUG78_25_25_11_2 : cFastB 25 25 11 103 25 25 = 180 := by decide +kernel
private theorem root_projectionUG78_25_25_11_2 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_projectionUG78_25_25_11_2 : buildCMid 25 25 11 103 (nmin (78 + 1) 25) 0 = cML_projectionUG78_25_25_11_2 := by decide +kernel
private theorem rl_projectionUG78_25_25_11_2 : buildRInf 2 180 200 1 = rIL_projectionUG78_25_25_11_2 := by decide +kernel
private theorem projectionUG78_25_25_11_2_0 : pluckerChunk 78 25 25 11 103 2 13 cML_projectionUG78_25_25_11_2 rIL_projectionUG78_25_25_11_2 180 26 102 0 0 = (111961, 544722) := by decide +kernel
private theorem projectionUG78_25_25_11_2_1 : pluckerChunk 78 25 25 11 103 2 13 cML_projectionUG78_25_25_11_2 rIL_projectionUG78_25_25_11_2 180 26 76 111961 544722 = (347692, 4142222) := by decide +kernel
private theorem projectionUG78_25_25_11_2_2 : pluckerChunk 78 25 25 11 103 2 13 cML_projectionUG78_25_25_11_2 rIL_projectionUG78_25_25_11_2 180 26 50 347692 4142222 = (464979, 8732498) := by decide +kernel
private theorem projectionUG78_25_25_11_2_3 : pluckerChunk 78 25 25 11 103 2 13 cML_projectionUG78_25_25_11_2 rIL_projectionUG78_25_25_11_2 180 26 24 464979 8732498 = (481054, 9692994) := by decide +kernel
private theorem projectionUG78_25_25_11_2_4 : pluckerChunk 78 25 25 11 103 2 13 cML_projectionUG78_25_25_11_2 rIL_projectionUG78_25_25_11_2 180 24 0 481054 9692994 = (481054, 9692994) := by decide +kernel
theorem projectionUG78_25_25_11_2 : pluckerUGFast 78 25 25 11 103 2 = (481054, 9692994) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG78_25_25_11_2 root_projectionUG78_25_25_11_2 cm_projectionUG78_25_25_11_2 rl_projectionUG78_25_25_11_2
  rw [show 25 + 103 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_25_25_11_2_0]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_25_25_11_2_1]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_25_25_11_2_2]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_25_25_11_2_3]
  exact projectionUG78_25_25_11_2_4
theorem projectionStats81_23_23_8 : triStatsFast 81 23 23 8 = (10152, 467520, 144876) := by decide +kernel

private theorem projectionRank59_81_23_23_8_0 : triRankChunk 59 23 23 8 70 12 0 = 159312 := by decide +kernel
private theorem projectionRank59_81_23_23_8_1 : triRankChunk 59 23 23 8 12 0 159312 = 177300 := by decide +kernel
theorem projectionRank59_81_23_23_8 : triRankFastB 59 81 23 23 8 = 177300 := by
  apply triRankFastB_of_chunk
  rw [show 81 + 1 = 70 + 12 by decide, triRankChunk_add, Nat.zero_add, projectionRank59_81_23_23_8_0]
  exact projectionRank59_81_23_23_8_1
private def cML_projectionUG81_23_23_8_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_projectionUG81_23_23_8_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132]
private theorem cMF_projectionUG81_23_23_8_0 : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_projectionUG81_23_23_8_0 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_projectionUG81_23_23_8_0 : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_projectionUG81_23_23_8_0 := by decide +kernel
private theorem rl_projectionUG81_23_23_8_0 : buildRInf 0 144 200 1 = rIL_projectionUG81_23_23_8_0 := by decide +kernel
private theorem projectionUG81_23_23_8_0_0 : pluckerChunk 81 23 23 8 104 0 12 cML_projectionUG81_23_23_8_0 rIL_projectionUG81_23_23_8_0 144 26 101 0 0 = (114211, 344138) := by decide +kernel
private theorem projectionUG81_23_23_8_0_1 : pluckerChunk 81 23 23 8 104 0 12 cML_projectionUG81_23_23_8_0 rIL_projectionUG81_23_23_8_0 144 26 75 114211 344138 = (324320, 3211804) := by decide +kernel
private theorem projectionUG81_23_23_8_0_2 : pluckerChunk 81 23 23 8 104 0 12 cML_projectionUG81_23_23_8_0 rIL_projectionUG81_23_23_8_0 144 26 49 324320 3211804 = (440436, 7578868) := by decide +kernel
private theorem projectionUG81_23_23_8_0_3 : pluckerChunk 81 23 23 8 104 0 12 cML_projectionUG81_23_23_8_0 rIL_projectionUG81_23_23_8_0 144 26 23 440436 7578868 = (466072, 9100510) := by decide +kernel
private theorem projectionUG81_23_23_8_0_4 : pluckerChunk 81 23 23 8 104 0 12 cML_projectionUG81_23_23_8_0 rIL_projectionUG81_23_23_8_0 144 23 0 466072 9100510 = (466072, 9100510) := by decide +kernel
theorem projectionUG81_23_23_8_0 : pluckerUGFast 81 23 23 8 104 0 = (466072, 9100510) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG81_23_23_8_0 root_projectionUG81_23_23_8_0 cm_projectionUG81_23_23_8_0 rl_projectionUG81_23_23_8_0
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_0_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_0_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_0_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_0_3]
  exact projectionUG81_23_23_8_0_4
private def cML_projectionUG81_23_23_8_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_projectionUG81_23_23_8_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem cMF_projectionUG81_23_23_8_1 : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_projectionUG81_23_23_8_1 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_projectionUG81_23_23_8_1 : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_projectionUG81_23_23_8_1 := by decide +kernel
private theorem rl_projectionUG81_23_23_8_1 : buildRInf 1 144 200 1 = rIL_projectionUG81_23_23_8_1 := by decide +kernel
private theorem projectionUG81_23_23_8_1_0 : pluckerChunk 81 23 23 8 104 1 12 cML_projectionUG81_23_23_8_1 rIL_projectionUG81_23_23_8_1 144 26 101 0 0 = (112485, 457703) := by decide +kernel
private theorem projectionUG81_23_23_8_1_1 : pluckerChunk 81 23 23 8 104 1 12 cML_projectionUG81_23_23_8_1 rIL_projectionUG81_23_23_8_1 144 26 75 112485 457703 = (314404, 3632348) := by decide +kernel
private theorem projectionUG81_23_23_8_1_2 : pluckerChunk 81 23 23 8 104 1 12 cML_projectionUG81_23_23_8_1 rIL_projectionUG81_23_23_8_1 144 26 49 314404 3632348 = (421004, 7898896) := by decide +kernel
private theorem projectionUG81_23_23_8_1_3 : pluckerChunk 81 23 23 8 104 1 12 cML_projectionUG81_23_23_8_1 rIL_projectionUG81_23_23_8_1 144 26 23 421004 7898896 = (440330, 9081902) := by decide +kernel
private theorem projectionUG81_23_23_8_1_4 : pluckerChunk 81 23 23 8 104 1 12 cML_projectionUG81_23_23_8_1 rIL_projectionUG81_23_23_8_1 144 23 0 440330 9081902 = (440330, 9081902) := by decide +kernel
theorem projectionUG81_23_23_8_1 : pluckerUGFast 81 23 23 8 104 1 = (440330, 9081902) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG81_23_23_8_1 root_projectionUG81_23_23_8_1 cm_projectionUG81_23_23_8_1 rl_projectionUG81_23_23_8_1
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_1_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_1_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_1_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_1_3]
  exact projectionUG81_23_23_8_1_4
private def cML_projectionUG81_23_23_8_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_projectionUG81_23_23_8_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135]
private theorem cMF_projectionUG81_23_23_8_2 : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_projectionUG81_23_23_8_2 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_projectionUG81_23_23_8_2 : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_projectionUG81_23_23_8_2 := by decide +kernel
private theorem rl_projectionUG81_23_23_8_2 : buildRInf 2 144 200 1 = rIL_projectionUG81_23_23_8_2 := by decide +kernel
private theorem projectionUG81_23_23_8_2_0 : pluckerChunk 81 23 23 8 104 2 12 cML_projectionUG81_23_23_8_2 rIL_projectionUG81_23_23_8_2 144 26 101 0 0 = (110774, 566744) := by decide +kernel
private theorem projectionUG81_23_23_8_2_1 : pluckerChunk 81 23 23 8 104 2 12 cML_projectionUG81_23_23_8_2 rIL_projectionUG81_23_23_8_2 144 26 75 110774 566744 = (305358, 3991662) := by decide +kernel
private theorem projectionUG81_23_23_8_2_2 : pluckerChunk 81 23 23 8 104 2 12 cML_projectionUG81_23_23_8_2 rIL_projectionUG81_23_23_8_2 144 26 49 305358 3991662 = (403768, 8135906) := by decide +kernel
private theorem projectionUG81_23_23_8_2_3 : pluckerChunk 81 23 23 8 104 2 12 cML_projectionUG81_23_23_8_2 rIL_projectionUG81_23_23_8_2 144 26 23 403768 8135906 = (418313, 9050662) := by decide +kernel
private theorem projectionUG81_23_23_8_2_4 : pluckerChunk 81 23 23 8 104 2 12 cML_projectionUG81_23_23_8_2 rIL_projectionUG81_23_23_8_2 144 23 0 418313 9050662 = (418313, 9050662) := by decide +kernel
theorem projectionUG81_23_23_8_2 : pluckerUGFast 81 23 23 8 104 2 = (418313, 9050662) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG81_23_23_8_2 root_projectionUG81_23_23_8_2 cm_projectionUG81_23_23_8_2 rl_projectionUG81_23_23_8_2
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_2_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_2_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_2_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_2_3]
  exact projectionUG81_23_23_8_2_4
private def cML_projectionUG81_23_23_8_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_projectionUG81_23_23_8_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139]
private theorem cMF_projectionUG81_23_23_8_4 : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_projectionUG81_23_23_8_4 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_projectionUG81_23_23_8_4 : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_projectionUG81_23_23_8_4 := by decide +kernel
private theorem rl_projectionUG81_23_23_8_4 : buildRInf 4 144 200 1 = rIL_projectionUG81_23_23_8_4 := by decide +kernel
private theorem projectionUG81_23_23_8_4_0 : pluckerChunk 81 23 23 8 104 4 12 cML_projectionUG81_23_23_8_4 rIL_projectionUG81_23_23_8_4 144 26 101 0 0 = (107429, 769542) := by decide +kernel
private theorem projectionUG81_23_23_8_4_1 : pluckerChunk 81 23 23 8 104 4 12 cML_projectionUG81_23_23_8_4 rIL_projectionUG81_23_23_8_4 144 26 75 107429 769542 = (289486, 4565323) := by decide +kernel
private theorem projectionUG81_23_23_8_4_2 : pluckerChunk 81 23 23 8 104 4 12 cML_projectionUG81_23_23_8_4 rIL_projectionUG81_23_23_8_4 144 26 49 289486 4565323 = (374532, 8434278) := by decide +kernel
private theorem projectionUG81_23_23_8_4_3 : pluckerChunk 81 23 23 8 104 4 12 cML_projectionUG81_23_23_8_4 rIL_projectionUG81_23_23_8_4 144 26 23 374532 8434278 = (382703, 8971920) := by decide +kernel
private theorem projectionUG81_23_23_8_4_4 : pluckerChunk 81 23 23 8 104 4 12 cML_projectionUG81_23_23_8_4 rIL_projectionUG81_23_23_8_4 144 23 0 382703 8971920 = (382703, 8971920) := by decide +kernel
theorem projectionUG81_23_23_8_4 : pluckerUGFast 81 23 23 8 104 4 = (382703, 8971920) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG81_23_23_8_4 root_projectionUG81_23_23_8_4 cm_projectionUG81_23_23_8_4 rl_projectionUG81_23_23_8_4
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_4_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_4_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_4_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_4_3]
  exact projectionUG81_23_23_8_4_4
private def cML_projectionUG81_23_23_8_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_projectionUG81_23_23_8_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141]
private theorem cMF_projectionUG81_23_23_8_7 : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_projectionUG81_23_23_8_7 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_projectionUG81_23_23_8_7 : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_projectionUG81_23_23_8_7 := by decide +kernel
private theorem rl_projectionUG81_23_23_8_7 : buildRInf 7 144 200 1 = rIL_projectionUG81_23_23_8_7 := by decide +kernel
private theorem projectionUG81_23_23_8_7_0 : pluckerChunk 81 23 23 8 104 7 12 cML_projectionUG81_23_23_8_7 rIL_projectionUG81_23_23_8_7 144 26 101 0 0 = (102463, 1045515) := by decide +kernel
private theorem projectionUG81_23_23_8_7_1 : pluckerChunk 81 23 23 8 104 7 12 cML_projectionUG81_23_23_8_7 rIL_projectionUG81_23_23_8_7 144 26 75 102463 1045515 = (269462, 5186871) := by decide +kernel
private theorem projectionUG81_23_23_8_7_2 : pluckerChunk 81 23 23 8 104 7 12 cML_projectionUG81_23_23_8_7 rIL_projectionUG81_23_23_8_7 144 26 49 269462 5186871 = (339158, 8619525) := by decide +kernel
private theorem projectionUG81_23_23_8_7_3 : pluckerChunk 81 23 23 8 104 7 12 cML_projectionUG81_23_23_8_7 rIL_projectionUG81_23_23_8_7 144 26 23 339158 8619525 = (342356, 8841708) := by decide +kernel
private theorem projectionUG81_23_23_8_7_4 : pluckerChunk 81 23 23 8 104 7 12 cML_projectionUG81_23_23_8_7 rIL_projectionUG81_23_23_8_7 144 23 0 342356 8841708 = (342356, 8841708) := by decide +kernel
theorem projectionUG81_23_23_8_7 : pluckerUGFast 81 23 23 8 104 7 = (342356, 8841708) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG81_23_23_8_7 root_projectionUG81_23_23_8_7 cm_projectionUG81_23_23_8_7 rl_projectionUG81_23_23_8_7
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_7_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_7_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_7_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_7_3]
  exact projectionUG81_23_23_8_7_4
private def cML_projectionUG81_23_23_8_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_projectionUG81_23_23_8_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132]
private theorem cMF_projectionUG81_23_23_8_8 : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_projectionUG81_23_23_8_8 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_projectionUG81_23_23_8_8 : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_projectionUG81_23_23_8_8 := by decide +kernel
private theorem rl_projectionUG81_23_23_8_8 : buildRInf 8 144 200 1 = rIL_projectionUG81_23_23_8_8 := by decide +kernel
private theorem projectionUG81_23_23_8_8_0 : pluckerChunk 81 23 23 8 104 8 12 cML_projectionUG81_23_23_8_8 rIL_projectionUG81_23_23_8_8 144 26 101 0 0 = (100814, 1130521) := by decide +kernel
private theorem projectionUG81_23_23_8_8_1 : pluckerChunk 81 23 23 8 104 8 12 cML_projectionUG81_23_23_8_8 rIL_projectionUG81_23_23_8_8 144 26 75 100814 1130521 = (263465, 5349560) := by decide +kernel
private theorem projectionUG81_23_23_8_8_2 : pluckerChunk 81 23 23 8 104 8 12 cML_projectionUG81_23_23_8_8 rIL_projectionUG81_23_23_8_8 144 26 49 263465 5349560 = (328816, 8635110) := by decide +kernel
private theorem projectionUG81_23_23_8_8_3 : pluckerChunk 81 23 23 8 104 8 12 cML_projectionUG81_23_23_8_8 rIL_projectionUG81_23_23_8_8 144 26 23 328816 8635110 = (331071, 8794292) := by decide +kernel
private theorem projectionUG81_23_23_8_8_4 : pluckerChunk 81 23 23 8 104 8 12 cML_projectionUG81_23_23_8_8 rIL_projectionUG81_23_23_8_8 144 23 0 331071 8794292 = (331071, 8794292) := by decide +kernel
theorem projectionUG81_23_23_8_8 : pluckerUGFast 81 23 23 8 104 8 = (331071, 8794292) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG81_23_23_8_8 root_projectionUG81_23_23_8_8 cm_projectionUG81_23_23_8_8 rl_projectionUG81_23_23_8_8
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_8_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_8_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_8_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_8_3]
  exact projectionUG81_23_23_8_8_4
private def cML_projectionUG81_23_23_8_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_projectionUG81_23_23_8_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137]
private theorem cMF_projectionUG81_23_23_8_9 : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_projectionUG81_23_23_8_9 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_projectionUG81_23_23_8_9 : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_projectionUG81_23_23_8_9 := by decide +kernel
private theorem rl_projectionUG81_23_23_8_9 : buildRInf 9 144 200 1 = rIL_projectionUG81_23_23_8_9 := by decide +kernel
private theorem projectionUG81_23_23_8_9_0 : pluckerChunk 81 23 23 8 104 9 12 cML_projectionUG81_23_23_8_9 rIL_projectionUG81_23_23_8_9 144 26 101 0 0 = (99168, 1212069) := by decide +kernel
private theorem projectionUG81_23_23_8_9_1 : pluckerChunk 81 23 23 8 104 9 12 cML_projectionUG81_23_23_8_9 rIL_projectionUG81_23_23_8_9 144 26 75 99168 1212069 = (257689, 5495431) := by decide +kernel
private theorem projectionUG81_23_23_8_9_2 : pluckerChunk 81 23 23 8 104 9 12 cML_projectionUG81_23_23_8_9 rIL_projectionUG81_23_23_8_9 144 26 49 257689 5495431 = (318948, 8633121) := by decide +kernel
private theorem projectionUG81_23_23_8_9_3 : pluckerChunk 81 23 23 8 104 9 12 cML_projectionUG81_23_23_8_9 rIL_projectionUG81_23_23_8_9 144 26 23 318948 8633121 = (320493, 8743867) := by decide +kernel
private theorem projectionUG81_23_23_8_9_4 : pluckerChunk 81 23 23 8 104 9 12 cML_projectionUG81_23_23_8_9 rIL_projectionUG81_23_23_8_9 144 23 0 320493 8743867 = (320493, 8743867) := by decide +kernel
theorem projectionUG81_23_23_8_9 : pluckerUGFast 81 23 23 8 104 9 = (320493, 8743867) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG81_23_23_8_9 root_projectionUG81_23_23_8_9 cm_projectionUG81_23_23_8_9 rl_projectionUG81_23_23_8_9
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_9_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_9_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_9_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_9_3]
  exact projectionUG81_23_23_8_9_4
private def cML_projectionUG81_23_23_8_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_projectionUG81_23_23_8_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141]
private theorem cMF_projectionUG81_23_23_8_10 : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_projectionUG81_23_23_8_10 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_projectionUG81_23_23_8_10 : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_projectionUG81_23_23_8_10 := by decide +kernel
private theorem rl_projectionUG81_23_23_8_10 : buildRInf 10 144 200 1 = rIL_projectionUG81_23_23_8_10 := by decide +kernel
private theorem projectionUG81_23_23_8_10_0 : pluckerChunk 81 23 23 8 104 10 12 cML_projectionUG81_23_23_8_10 rIL_projectionUG81_23_23_8_10 144 26 101 0 0 = (97525, 1290174) := by decide +kernel
private theorem projectionUG81_23_23_8_10_1 : pluckerChunk 81 23 23 8 104 10 12 cML_projectionUG81_23_23_8_10 rIL_projectionUG81_23_23_8_10 144 26 75 97525 1290174 = (252043, 5627000) := by decide +kernel
private theorem projectionUG81_23_23_8_10_2 : pluckerChunk 81 23 23 8 104 10 12 cML_projectionUG81_23_23_8_10 rIL_projectionUG81_23_23_8_10 144 26 49 252043 5627000 = (309367, 8614350) := by decide +kernel
private theorem projectionUG81_23_23_8_10_3 : pluckerChunk 81 23 23 8 104 10 12 cML_projectionUG81_23_23_8_10 rIL_projectionUG81_23_23_8_10 144 26 23 309367 8614350 = (310374, 8687641) := by decide +kernel
private theorem projectionUG81_23_23_8_10_4 : pluckerChunk 81 23 23 8 104 10 12 cML_projectionUG81_23_23_8_10 rIL_projectionUG81_23_23_8_10 144 23 0 310374 8687641 = (310374, 8687641) := by decide +kernel
theorem projectionUG81_23_23_8_10 : pluckerUGFast 81 23 23 8 104 10 = (310374, 8687641) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG81_23_23_8_10 root_projectionUG81_23_23_8_10 cm_projectionUG81_23_23_8_10 rl_projectionUG81_23_23_8_10
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_10_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_10_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_10_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_10_3]
  exact projectionUG81_23_23_8_10_4
private def cML_projectionUG81_23_23_8_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_projectionUG81_23_23_8_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127]
private theorem cMF_projectionUG81_23_23_8_15 : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_projectionUG81_23_23_8_15 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_projectionUG81_23_23_8_15 : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_projectionUG81_23_23_8_15 := by decide +kernel
private theorem rl_projectionUG81_23_23_8_15 : buildRInf 15 144 200 1 = rIL_projectionUG81_23_23_8_15 := by decide +kernel
private theorem projectionUG81_23_23_8_15_0 : pluckerChunk 81 23 23 8 104 15 12 cML_projectionUG81_23_23_8_15 rIL_projectionUG81_23_23_8_15 144 26 101 0 0 = (89352, 1629689) := by decide +kernel
private theorem projectionUG81_23_23_8_15_1 : pluckerChunk 81 23 23 8 104 15 12 cML_projectionUG81_23_23_8_15 rIL_projectionUG81_23_23_8_15 144 26 75 89352 1629689 = (224968, 6099479) := by decide +kernel
private theorem projectionUG81_23_23_8_15_2 : pluckerChunk 81 23 23 8 104 15 12 cML_projectionUG81_23_23_8_15 rIL_projectionUG81_23_23_8_15 144 26 49 224968 6099479 = (264536, 8315178) := by decide +kernel
private theorem projectionUG81_23_23_8_15_3 : pluckerChunk 81 23 23 8 104 15 12 cML_projectionUG81_23_23_8_15 rIL_projectionUG81_23_23_8_15 144 26 23 264536 8315178 = (264553, 8316519) := by decide +kernel
private theorem projectionUG81_23_23_8_15_4 : pluckerChunk 81 23 23 8 104 15 12 cML_projectionUG81_23_23_8_15 rIL_projectionUG81_23_23_8_15 144 23 0 264553 8316519 = (264553, 8316519) := by decide +kernel
theorem projectionUG81_23_23_8_15 : pluckerUGFast 81 23 23 8 104 15 = (264553, 8316519) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG81_23_23_8_15 root_projectionUG81_23_23_8_15 cm_projectionUG81_23_23_8_15 rl_projectionUG81_23_23_8_15
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_15_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_15_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_15_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG81_23_23_8_15_3]
  exact projectionUG81_23_23_8_15_4
theorem projectionStats82_24_24_9 : triStatsFast 82 24 24 9 = (11360, 531560, 171005) := by decide +kernel

private theorem projectionRank60_82_24_24_9_0 : triRankChunk 60 24 24 9 70 13 0 = 179054 := by decide +kernel
private theorem projectionRank60_82_24_24_9_1 : triRankChunk 60 24 24 9 13 0 179054 = 201774 := by decide +kernel
theorem projectionRank60_82_24_24_9 : triRankFastB 60 82 24 24 9 = 201774 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, projectionRank60_82_24_24_9_0]
  exact projectionRank60_82_24_24_9_1
private def cML_projectionUG82_24_24_9_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_projectionUG82_24_24_9_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156]
private theorem cMF_projectionUG82_24_24_9_0 : cFastB 24 24 9 106 24 24 = 160 := by decide +kernel
private theorem root_projectionUG82_24_24_9_0 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_projectionUG82_24_24_9_0 : buildCMid 24 24 9 106 (nmin (82 + 1) 24) 0 = cML_projectionUG82_24_24_9_0 := by decide +kernel
private theorem rl_projectionUG82_24_24_9_0 : buildRInf 0 160 200 1 = rIL_projectionUG82_24_24_9_0 := by decide +kernel
private theorem projectionUG82_24_24_9_0_0 : pluckerChunk 82 24 24 9 106 0 12 cML_projectionUG82_24_24_9_0 rIL_projectionUG82_24_24_9_0 160 26 104 0 0 = (119490, 349374) := by decide +kernel
private theorem projectionUG82_24_24_9_0_1 : pluckerChunk 82 24 24 9 106 0 12 cML_projectionUG82_24_24_9_0 rIL_projectionUG82_24_24_9_0 160 26 78 119490 349374 = (359411, 3390102) := by decide +kernel
private theorem projectionUG82_24_24_9_0_2 : pluckerChunk 82 24 24 9 106 0 12 cML_projectionUG82_24_24_9_0 rIL_projectionUG82_24_24_9_0 160 26 52 359411 3390102 = (496223, 8357350) := by decide +kernel
private theorem projectionUG82_24_24_9_0_3 : pluckerChunk 82 24 24 9 106 0 12 cML_projectionUG82_24_24_9_0 rIL_projectionUG82_24_24_9_0 160 26 26 496223 8357350 = (530661, 10372930) := by decide +kernel
private theorem projectionUG82_24_24_9_0_4 : pluckerChunk 82 24 24 9 106 0 12 cML_projectionUG82_24_24_9_0 rIL_projectionUG82_24_24_9_0 160 26 0 530661 10372930 = (530685, 10374846) := by decide +kernel
theorem projectionUG82_24_24_9_0 : pluckerUGFast 82 24 24 9 106 0 = (530685, 10374846) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG82_24_24_9_0 root_projectionUG82_24_24_9_0 cm_projectionUG82_24_24_9_0 rl_projectionUG82_24_24_9_0
  rw [show 24 + 106 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, projectionUG82_24_24_9_0_0]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, projectionUG82_24_24_9_0_1]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, projectionUG82_24_24_9_0_2]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, projectionUG82_24_24_9_0_3]
  exact projectionUG82_24_24_9_0_4
private def cML_projectionUG82_24_24_9_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_projectionUG82_24_24_9_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147]
private theorem cMF_projectionUG82_24_24_9_2 : cFastB 24 24 9 106 24 24 = 160 := by decide +kernel
private theorem root_projectionUG82_24_24_9_2 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_projectionUG82_24_24_9_2 : buildCMid 24 24 9 106 (nmin (82 + 1) 24) 0 = cML_projectionUG82_24_24_9_2 := by decide +kernel
private theorem rl_projectionUG82_24_24_9_2 : buildRInf 2 160 200 1 = rIL_projectionUG82_24_24_9_2 := by decide +kernel
private theorem projectionUG82_24_24_9_2_0 : pluckerChunk 82 24 24 9 106 2 12 cML_projectionUG82_24_24_9_2 rIL_projectionUG82_24_24_9_2 160 26 104 0 0 = (116035, 577162) := by decide +kernel
private theorem projectionUG82_24_24_9_2_1 : pluckerChunk 82 24 24 9 106 2 12 cML_projectionUG82_24_24_9_2 rIL_projectionUG82_24_24_9_2 160 26 78 116035 577162 = (339078, 4263314) := by decide +kernel
private theorem projectionUG82_24_24_9_2_2 : pluckerChunk 82 24 24 9 106 2 12 cML_projectionUG82_24_24_9_2 rIL_projectionUG82_24_24_9_2 160 26 52 339078 4263314 = (455922, 9043882) := by decide +kernel
private theorem projectionUG82_24_24_9_2_3 : pluckerChunk 82 24 24 9 106 2 12 cML_projectionUG82_24_24_9_2 rIL_projectionUG82_24_24_9_2 160 26 26 455922 9043882 = (476434, 10317442) := by decide +kernel
private theorem projectionUG82_24_24_9_2_4 : pluckerChunk 82 24 24 9 106 2 12 cML_projectionUG82_24_24_9_2 rIL_projectionUG82_24_24_9_2 160 26 0 476434 10317442 = (476434, 10317442) := by decide +kernel
theorem projectionUG82_24_24_9_2 : pluckerUGFast 82 24 24 9 106 2 = (476434, 10317442) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG82_24_24_9_2 root_projectionUG82_24_24_9_2 cm_projectionUG82_24_24_9_2 rl_projectionUG82_24_24_9_2
  rw [show 24 + 106 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, projectionUG82_24_24_9_2_0]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, projectionUG82_24_24_9_2_1]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, projectionUG82_24_24_9_2_2]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, projectionUG82_24_24_9_2_3]
  exact projectionUG82_24_24_9_2_4
private def cML_projectionUG82_24_24_9_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_projectionUG82_24_24_9_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144]
private theorem cMF_projectionUG82_24_24_9_11 : cFastB 24 24 9 106 24 24 = 160 := by decide +kernel
private theorem root_projectionUG82_24_24_9_11 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_projectionUG82_24_24_9_11 : buildCMid 24 24 9 106 (nmin (82 + 1) 24) 0 = cML_projectionUG82_24_24_9_11 := by decide +kernel
private theorem rl_projectionUG82_24_24_9_11 : buildRInf 11 160 200 1 = rIL_projectionUG82_24_24_9_11 := by decide +kernel
private theorem projectionUG82_24_24_9_11_0 : pluckerChunk 82 24 24 9 106 11 12 cML_projectionUG82_24_24_9_11 rIL_projectionUG82_24_24_9_11 160 26 104 0 0 = (100781, 1413875) := by decide +kernel
private theorem projectionUG82_24_24_9_11_1 : pluckerChunk 82 24 24 9 106 11 12 cML_projectionUG82_24_24_9_11 rIL_projectionUG82_24_24_9_11 160 26 78 100781 1413875 = (274487, 6295193) := by decide +kernel
private theorem projectionUG82_24_24_9_11_2 : pluckerChunk 82 24 24 9 106 11 12 cML_projectionUG82_24_24_9_11 rIL_projectionUG82_24_24_9_11 160 26 52 274487 6295193 = (340183, 9726995) := by decide +kernel
private theorem projectionUG82_24_24_9_11_3 : pluckerChunk 82 24 24 9 106 11 12 cML_projectionUG82_24_24_9_11 rIL_projectionUG82_24_24_9_11 160 26 26 340183 9726995 = (341600, 9830278) := by decide +kernel
private theorem projectionUG82_24_24_9_11_4 : pluckerChunk 82 24 24 9 106 11 12 cML_projectionUG82_24_24_9_11 rIL_projectionUG82_24_24_9_11 160 26 0 341600 9830278 = (341600, 9830278) := by decide +kernel
theorem projectionUG82_24_24_9_11 : pluckerUGFast 82 24 24 9 106 11 = (341600, 9830278) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG82_24_24_9_11 root_projectionUG82_24_24_9_11 cm_projectionUG82_24_24_9_11 rl_projectionUG82_24_24_9_11
  rw [show 24 + 106 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, projectionUG82_24_24_9_11_0]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, projectionUG82_24_24_9_11_1]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, projectionUG82_24_24_9_11_2]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, projectionUG82_24_24_9_11_3]
  exact projectionUG82_24_24_9_11_4
private def cML_projectionUG82_24_24_9_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_projectionUG82_24_24_9_16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem cMF_projectionUG82_24_24_9_16 : cFastB 24 24 9 106 24 24 = 160 := by decide +kernel
private theorem root_projectionUG82_24_24_9_16 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_projectionUG82_24_24_9_16 : buildCMid 24 24 9 106 (nmin (82 + 1) 24) 0 = cML_projectionUG82_24_24_9_16 := by decide +kernel
private theorem rl_projectionUG82_24_24_9_16 : buildRInf 16 160 200 1 = rIL_projectionUG82_24_24_9_16 := by decide +kernel
private theorem projectionUG82_24_24_9_16_0 : pluckerChunk 82 24 24 9 106 16 12 cML_projectionUG82_24_24_9_16 rIL_projectionUG82_24_24_9_16 160 26 104 0 0 = (92352, 1757921) := by decide +kernel
private theorem projectionUG82_24_24_9_16_1 : pluckerChunk 82 24 24 9 106 16 12 cML_projectionUG82_24_24_9_16 rIL_projectionUG82_24_24_9_16 160 26 78 92352 1757921 = (245154, 6796201) := by decide +kernel
private theorem projectionUG82_24_24_9_16_2 : pluckerChunk 82 24 24 9 106 16 12 cML_projectionUG82_24_24_9_16 rIL_projectionUG82_24_24_9_16 160 26 52 245154 6796201 = (291092, 9376271) := by decide +kernel
private theorem projectionUG82_24_24_9_16_3 : pluckerChunk 82 24 24 9 106 16 12 cML_projectionUG82_24_24_9_16 rIL_projectionUG82_24_24_9_16 160 26 26 291092 9376271 = (291151, 9380912) := by decide +kernel
private theorem projectionUG82_24_24_9_16_4 : pluckerChunk 82 24 24 9 106 16 12 cML_projectionUG82_24_24_9_16 rIL_projectionUG82_24_24_9_16 160 26 0 291151 9380912 = (291151, 9380912) := by decide +kernel
theorem projectionUG82_24_24_9_16 : pluckerUGFast 82 24 24 9 106 16 = (291151, 9380912) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG82_24_24_9_16 root_projectionUG82_24_24_9_16 cm_projectionUG82_24_24_9_16 rl_projectionUG82_24_24_9_16
  rw [show 24 + 106 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, projectionUG82_24_24_9_16_0]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, projectionUG82_24_24_9_16_1]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, projectionUG82_24_24_9_16_2]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, projectionUG82_24_24_9_16_3]
  exact projectionUG82_24_24_9_16_4
theorem projectionStats85_25_25_10 : triStatsFast 85 25 25 10 = (12936, 627880, 204710) := by decide +kernel

private theorem projectionRank62_85_25_25_10_0 : triRankChunk 62 25 25 10 70 16 0 = 196305 := by decide +kernel
private theorem projectionRank62_85_25_25_10_1 : triRankChunk 62 25 25 10 16 0 196305 = 236037 := by decide +kernel
theorem projectionRank62_85_25_25_10 : triRankFastB 62 85 25 25 10 = 236037 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, projectionRank62_85_25_25_10_0]
  exact projectionRank62_85_25_25_10_1
private def cML_projectionUG85_25_25_10_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_projectionUG85_25_25_10_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166]
private theorem cMF_projectionUG85_25_25_10_1 : cFastB 25 25 10 110 25 25 = 176 := by decide +kernel
private theorem root_projectionUG85_25_25_10_1 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_projectionUG85_25_25_10_1 : buildCMid 25 25 10 110 (nmin (85 + 1) 25) 0 = cML_projectionUG85_25_25_10_1 := by decide +kernel
private theorem rl_projectionUG85_25_25_10_1 : buildRInf 1 176 200 1 = rIL_projectionUG85_25_25_10_1 := by decide +kernel
private theorem projectionUG85_25_25_10_1_0 : pluckerChunk 85 25 25 10 110 1 13 cML_projectionUG85_25_25_10_1 rIL_projectionUG85_25_25_10_1 176 26 109 0 0 = (125032, 485228) := by decide +kernel
private theorem projectionUG85_25_25_10_1_1 : pluckerChunk 85 25 25 10 110 1 13 cML_projectionUG85_25_25_10_1 rIL_projectionUG85_25_25_10_1 176 26 83 125032 485228 = (395391, 4202448) := by decide +kernel
private theorem projectionUG85_25_25_10_1_2 : pluckerChunk 85 25 25 10 110 1 13 cML_projectionUG85_25_25_10_1 rIL_projectionUG85_25_25_10_1 176 26 57 395391 4202448 = (551521, 10081828) := by decide +kernel
private theorem projectionUG85_25_25_10_1_3 : pluckerChunk 85 25 25 10 110 1 13 cML_projectionUG85_25_25_10_1 rIL_projectionUG85_25_25_10_1 176 26 31 551521 10081828 = (593830, 12628563) := by decide +kernel
private theorem projectionUG85_25_25_10_1_4 : pluckerChunk 85 25 25 10 110 1 13 cML_projectionUG85_25_25_10_1 rIL_projectionUG85_25_25_10_1 176 26 5 593830 12628563 = (593941, 12637551) := by decide +kernel
private theorem projectionUG85_25_25_10_1_5 : pluckerChunk 85 25 25 10 110 1 13 cML_projectionUG85_25_25_10_1 rIL_projectionUG85_25_25_10_1 176 5 0 593941 12637551 = (593941, 12637551) := by decide +kernel
theorem projectionUG85_25_25_10_1 : pluckerUGFast 85 25 25 10 110 1 = (593941, 12637551) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG85_25_25_10_1 root_projectionUG85_25_25_10_1 cm_projectionUG85_25_25_10_1 rl_projectionUG85_25_25_10_1
  rw [show 25 + 110 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, projectionUG85_25_25_10_1_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, projectionUG85_25_25_10_1_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, projectionUG85_25_25_10_1_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, projectionUG85_25_25_10_1_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, projectionUG85_25_25_10_1_4]
  exact projectionUG85_25_25_10_1_5
private def cML_projectionUG85_25_25_10_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_projectionUG85_25_25_10_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem cMF_projectionUG85_25_25_10_2 : cFastB 25 25 10 110 25 25 = 176 := by decide +kernel
private theorem root_projectionUG85_25_25_10_2 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_projectionUG85_25_25_10_2 : buildCMid 25 25 10 110 (nmin (85 + 1) 25) 0 = cML_projectionUG85_25_25_10_2 := by decide +kernel
private theorem rl_projectionUG85_25_25_10_2 : buildRInf 2 176 200 1 = rIL_projectionUG85_25_25_10_2 := by decide +kernel
private theorem projectionUG85_25_25_10_2_0 : pluckerChunk 85 25 25 10 110 2 13 cML_projectionUG85_25_25_10_2 rIL_projectionUG85_25_25_10_2 176 26 109 0 0 = (123303, 602833) := by decide +kernel
private theorem projectionUG85_25_25_10_2_1 : pluckerChunk 85 25 25 10 110 2 13 cML_projectionUG85_25_25_10_2 rIL_projectionUG85_25_25_10_2 176 26 83 123303 602833 = (385016, 4672836) := by decide +kernel
private theorem projectionUG85_25_25_10_2_2 : pluckerChunk 85 25 25 10 110 2 13 cML_projectionUG85_25_25_10_2 rIL_projectionUG85_25_25_10_2 176 26 57 385016 4672836 = (530850, 10483472) := by decide +kernel
private theorem projectionUG85_25_25_10_2_3 : pluckerChunk 85 25 25 10 110 2 13 cML_projectionUG85_25_25_10_2 rIL_projectionUG85_25_25_10_2 176 26 31 530850 10483472 = (565018, 12598513) := by decide +kernel
private theorem projectionUG85_25_25_10_2_4 : pluckerChunk 85 25 25 10 110 2 13 cML_projectionUG85_25_25_10_2 rIL_projectionUG85_25_25_10_2 176 26 5 565018 12598513 = (565021, 12598766) := by decide +kernel
private theorem projectionUG85_25_25_10_2_5 : pluckerChunk 85 25 25 10 110 2 13 cML_projectionUG85_25_25_10_2 rIL_projectionUG85_25_25_10_2 176 5 0 565021 12598766 = (565021, 12598766) := by decide +kernel
theorem projectionUG85_25_25_10_2 : pluckerUGFast 85 25 25 10 110 2 = (565021, 12598766) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG85_25_25_10_2 root_projectionUG85_25_25_10_2 cm_projectionUG85_25_25_10_2 rl_projectionUG85_25_25_10_2
  rw [show 25 + 110 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, projectionUG85_25_25_10_2_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, projectionUG85_25_25_10_2_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, projectionUG85_25_25_10_2_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, projectionUG85_25_25_10_2_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, projectionUG85_25_25_10_2_4]
  exact projectionUG85_25_25_10_2_5
private def cML_projectionUG85_25_25_10_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_projectionUG85_25_25_10_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165]
private theorem cMF_projectionUG85_25_25_10_5 : cFastB 25 25 10 110 25 25 = 176 := by decide +kernel
private theorem root_projectionUG85_25_25_10_5 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_projectionUG85_25_25_10_5 : buildCMid 25 25 10 110 (nmin (85 + 1) 25) 0 = cML_projectionUG85_25_25_10_5 := by decide +kernel
private theorem rl_projectionUG85_25_25_10_5 : buildRInf 5 176 200 1 = rIL_projectionUG85_25_25_10_5 := by decide +kernel
private theorem projectionUG85_25_25_10_5_0 : pluckerChunk 85 25 25 10 110 5 13 cML_projectionUG85_25_25_10_5 rIL_projectionUG85_25_25_10_5 176 26 109 0 0 = (118143, 933081) := by decide +kernel
private theorem projectionUG85_25_25_10_5_1 : pluckerChunk 85 25 25 10 110 5 13 cML_projectionUG85_25_25_10_5 rIL_projectionUG85_25_25_10_5 176 26 83 118143 933081 = (357984, 5770967) := by decide +kernel
private theorem projectionUG85_25_25_10_5_2 : pluckerChunk 85 25 25 10 110 5 13 cML_projectionUG85_25_25_10_5 rIL_projectionUG85_25_25_10_5 176 26 57 357984 5770967 = (479560, 11239807) := by decide +kernel
private theorem projectionUG85_25_25_10_5_3 : pluckerChunk 85 25 25 10 110 5 13 cML_projectionUG85_25_25_10_5 rIL_projectionUG85_25_25_10_5 176 26 31 479560 11239807 = (497680, 12435493) := by decide +kernel
private theorem projectionUG85_25_25_10_5_4 : pluckerChunk 85 25 25 10 110 5 13 cML_projectionUG85_25_25_10_5 rIL_projectionUG85_25_25_10_5 176 26 5 497680 12435493 = (497680, 12435493) := by decide +kernel
private theorem projectionUG85_25_25_10_5_5 : pluckerChunk 85 25 25 10 110 5 13 cML_projectionUG85_25_25_10_5 rIL_projectionUG85_25_25_10_5 176 5 0 497680 12435493 = (497680, 12435493) := by decide +kernel
theorem projectionUG85_25_25_10_5 : pluckerUGFast 85 25 25 10 110 5 = (497680, 12435493) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG85_25_25_10_5 root_projectionUG85_25_25_10_5 cm_projectionUG85_25_25_10_5 rl_projectionUG85_25_25_10_5
  rw [show 25 + 110 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, projectionUG85_25_25_10_5_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, projectionUG85_25_25_10_5_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, projectionUG85_25_25_10_5_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, projectionUG85_25_25_10_5_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, projectionUG85_25_25_10_5_4]
  exact projectionUG85_25_25_10_5_5
private def cML_projectionUG85_25_25_10_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_projectionUG85_25_25_10_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_projectionUG85_25_25_10_8 : cFastB 25 25 10 110 25 25 = 176 := by decide +kernel
private theorem root_projectionUG85_25_25_10_8 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_projectionUG85_25_25_10_8 : buildCMid 25 25 10 110 (nmin (85 + 1) 25) 0 = cML_projectionUG85_25_25_10_8 := by decide +kernel
private theorem rl_projectionUG85_25_25_10_8 : buildRInf 8 176 200 1 = rIL_projectionUG85_25_25_10_8 := by decide +kernel
private theorem projectionUG85_25_25_10_8_0 : pluckerChunk 85 25 25 10 110 8 13 cML_projectionUG85_25_25_10_8 rIL_projectionUG85_25_25_10_8 176 26 109 0 0 = (112995, 1231617) := by decide +kernel
private theorem projectionUG85_25_25_10_8_1 : pluckerChunk 85 25 25 10 110 8 13 cML_projectionUG85_25_25_10_8 rIL_projectionUG85_25_25_10_8 176 26 83 112995 1231617 = (335248, 6551907) := by decide +kernel
private theorem projectionUG85_25_25_10_8_2 : pluckerChunk 85 25 25 10 110 8 13 cML_projectionUG85_25_25_10_8 rIL_projectionUG85_25_25_10_8 176 26 57 335248 6551907 = (438624, 11591377) := by decide +kernel
private theorem projectionUG85_25_25_10_8_3 : pluckerChunk 85 25 25 10 110 8 13 cML_projectionUG85_25_25_10_8 rIL_projectionUG85_25_25_10_8 176 26 31 438624 11591377 = (448114, 12248772) := by decide +kernel
private theorem projectionUG85_25_25_10_8_4 : pluckerChunk 85 25 25 10 110 8 13 cML_projectionUG85_25_25_10_8 rIL_projectionUG85_25_25_10_8 176 26 5 448114 12248772 = (448114, 12248772) := by decide +kernel
private theorem projectionUG85_25_25_10_8_5 : pluckerChunk 85 25 25 10 110 8 13 cML_projectionUG85_25_25_10_8 rIL_projectionUG85_25_25_10_8 176 5 0 448114 12248772 = (448114, 12248772) := by decide +kernel
theorem projectionUG85_25_25_10_8 : pluckerUGFast 85 25 25 10 110 8 = (448114, 12248772) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG85_25_25_10_8 root_projectionUG85_25_25_10_8 cm_projectionUG85_25_25_10_8 rl_projectionUG85_25_25_10_8
  rw [show 25 + 110 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, projectionUG85_25_25_10_8_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, projectionUG85_25_25_10_8_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, projectionUG85_25_25_10_8_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, projectionUG85_25_25_10_8_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, projectionUG85_25_25_10_8_4]
  exact projectionUG85_25_25_10_8_5

end Koala7000.MiddleBanks
