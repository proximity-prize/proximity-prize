import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part5
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats60_16_16_4 : triStatsFast 60 16 16 4 = (3445, 116610, 32350) := by decide +kernel

private theorem projectionRank44_60_16_16_4_0 : triRankChunk 44 16 16 4 61 0 0 = 46100 := by decide +kernel
theorem projectionRank44_60_16_16_4 : triRankFastB 44 60 16 16 4 = 46100 := by
  apply triRankFastB_of_chunk
  exact projectionRank44_60_16_16_4_0
private def cML_projectionUG60_16_16_4_0 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 59, 62, 64]
private def rIL_projectionUG60_16_16_4_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_projectionUG60_16_16_4_0 : cFastB 16 16 4 76 16 16 = 65 := by decide +kernel
private theorem root_projectionUG60_16_16_4_0 : Nat.sqrt 65 = 8 := by decide +kernel
private theorem cm_projectionUG60_16_16_4_0 : buildCMid 16 16 4 76 (nmin (60 + 1) 16) 0 = cML_projectionUG60_16_16_4_0 := by decide +kernel
private theorem rl_projectionUG60_16_16_4_0 : buildRInf 0 65 200 1 = rIL_projectionUG60_16_16_4_0 := by decide +kernel
private theorem projectionUG60_16_16_4_0_0 : pluckerChunk 60 16 16 4 76 0 8 cML_projectionUG60_16_16_4_0 rIL_projectionUG60_16_16_4_0 65 26 66 0 0 = (52562, 225810) := by decide +kernel
private theorem projectionUG60_16_16_4_0_1 : pluckerChunk 60 16 16 4 76 0 8 cML_projectionUG60_16_16_4_0 rIL_projectionUG60_16_16_4_0 65 26 40 52562 225810 = (104556, 1288580) := by decide +kernel
private theorem projectionUG60_16_16_4_0_2 : pluckerChunk 60 16 16 4 76 0 8 cML_projectionUG60_16_16_4_0 rIL_projectionUG60_16_16_4_0 65 26 14 104556 1288580 = (115284, 1736360) := by decide +kernel
private theorem projectionUG60_16_16_4_0_3 : pluckerChunk 60 16 16 4 76 0 8 cML_projectionUG60_16_16_4_0 rIL_projectionUG60_16_16_4_0 65 14 0 115284 1736360 = (115284, 1736360) := by decide +kernel
theorem projectionUG60_16_16_4_0 : pluckerUGFast 60 16 16 4 76 0 = (115284, 1736360) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG60_16_16_4_0 root_projectionUG60_16_16_4_0 cm_projectionUG60_16_16_4_0 rl_projectionUG60_16_16_4_0
  rw [show 16 + 76 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_16_16_4_0_0]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_16_16_4_0_1]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_16_16_4_0_2]
  exact projectionUG60_16_16_4_0_3
private def cML_projectionUG60_16_16_4_2 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 59, 62, 64]
private def rIL_projectionUG60_16_16_4_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63]
private theorem cMF_projectionUG60_16_16_4_2 : cFastB 16 16 4 76 16 16 = 65 := by decide +kernel
private theorem root_projectionUG60_16_16_4_2 : Nat.sqrt 65 = 8 := by decide +kernel
private theorem cm_projectionUG60_16_16_4_2 : buildCMid 16 16 4 76 (nmin (60 + 1) 16) 0 = cML_projectionUG60_16_16_4_2 := by decide +kernel
private theorem rl_projectionUG60_16_16_4_2 : buildRInf 2 65 200 1 = rIL_projectionUG60_16_16_4_2 := by decide +kernel
private theorem projectionUG60_16_16_4_2_0 : pluckerChunk 60 16 16 4 76 2 8 cML_projectionUG60_16_16_4_2 rIL_projectionUG60_16_16_4_2 65 26 66 0 0 = (49699, 343204) := by decide +kernel
private theorem projectionUG60_16_16_4_2_1 : pluckerChunk 60 16 16 4 76 2 8 cML_projectionUG60_16_16_4_2 rIL_projectionUG60_16_16_4_2 65 26 40 49699 343204 = (94510, 1440118) := by decide +kernel
private theorem projectionUG60_16_16_4_2_2 : pluckerChunk 60 16 16 4 76 2 8 cML_projectionUG60_16_16_4_2 rIL_projectionUG60_16_16_4_2 65 26 14 94510 1440118 = (100759, 1720463) := by decide +kernel
private theorem projectionUG60_16_16_4_2_3 : pluckerChunk 60 16 16 4 76 2 8 cML_projectionUG60_16_16_4_2 rIL_projectionUG60_16_16_4_2 65 14 0 100759 1720463 = (100759, 1720463) := by decide +kernel
theorem projectionUG60_16_16_4_2 : pluckerUGFast 60 16 16 4 76 2 = (100759, 1720463) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG60_16_16_4_2 root_projectionUG60_16_16_4_2 cm_projectionUG60_16_16_4_2 rl_projectionUG60_16_16_4_2
  rw [show 16 + 76 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_16_16_4_2_0]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_16_16_4_2_1]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_16_16_4_2_2]
  exact projectionUG60_16_16_4_2_3
theorem projectionStats60_17_17_7 : triStatsFast 60 17 17 7 = (4620, 157564, 49688) := by decide +kernel

private theorem projectionRank44_60_17_17_7_0 : triRankChunk 44 17 17 7 61 0 0 = 60956 := by decide +kernel
theorem projectionRank44_60_17_17_7 : triRankFastB 44 60 17 17 7 = 60956 := by
  apply triRankFastB_of_chunk
  exact projectionRank44_60_17_17_7_0
private def cML_projectionUG60_17_17_7_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_projectionUG60_17_17_7_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_projectionUG60_17_17_7_0 : cFastB 17 17 7 77 17 17 = 88 := by decide +kernel
private theorem root_projectionUG60_17_17_7_0 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_projectionUG60_17_17_7_0 : buildCMid 17 17 7 77 (nmin (60 + 1) 17) 0 = cML_projectionUG60_17_17_7_0 := by decide +kernel
private theorem rl_projectionUG60_17_17_7_0 : buildRInf 0 88 200 1 = rIL_projectionUG60_17_17_7_0 := by decide +kernel
private theorem projectionUG60_17_17_7_0_0 : pluckerChunk 60 17 17 7 77 0 9 cML_projectionUG60_17_17_7_0 rIL_projectionUG60_17_17_7_0 88 26 68 0 0 = (65570, 238599) := by decide +kernel
private theorem projectionUG60_17_17_7_0_1 : pluckerChunk 60 17 17 7 77 0 9 cML_projectionUG60_17_17_7_0 rIL_projectionUG60_17_17_7_0 88 26 42 65570 238599 = (139878, 1596046) := by decide +kernel
private theorem projectionUG60_17_17_7_0_2 : pluckerChunk 60 17 17 7 77 0 9 cML_projectionUG60_17_17_7_0 rIL_projectionUG60_17_17_7_0 88 26 16 139878 1596046 = (157513, 2299542) := by decide +kernel
private theorem projectionUG60_17_17_7_0_3 : pluckerChunk 60 17 17 7 77 0 9 cML_projectionUG60_17_17_7_0 rIL_projectionUG60_17_17_7_0 88 16 0 157513 2299542 = (157513, 2299542) := by decide +kernel
theorem projectionUG60_17_17_7_0 : pluckerUGFast 60 17 17 7 77 0 = (157513, 2299542) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG60_17_17_7_0 root_projectionUG60_17_17_7_0 cm_projectionUG60_17_17_7_0 rl_projectionUG60_17_17_7_0
  rw [show 17 + 77 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_17_17_7_0_0]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_17_17_7_0_1]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_17_17_7_0_2]
  exact projectionUG60_17_17_7_0_3
private def cML_projectionUG60_17_17_7_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_projectionUG60_17_17_7_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_projectionUG60_17_17_7_1 : cFastB 17 17 7 77 17 17 = 88 := by decide +kernel
private theorem root_projectionUG60_17_17_7_1 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_projectionUG60_17_17_7_1 : buildCMid 17 17 7 77 (nmin (60 + 1) 17) 0 = cML_projectionUG60_17_17_7_1 := by decide +kernel
private theorem rl_projectionUG60_17_17_7_1 : buildRInf 1 88 200 1 = rIL_projectionUG60_17_17_7_1 := by decide +kernel
private theorem projectionUG60_17_17_7_1_0 : pluckerChunk 60 17 17 7 77 1 9 cML_projectionUG60_17_17_7_1 rIL_projectionUG60_17_17_7_1 88 26 68 0 0 = (63860, 312970) := by decide +kernel
private theorem projectionUG60_17_17_7_1_1 : pluckerChunk 60 17 17 7 77 1 9 cML_projectionUG60_17_17_7_1 rIL_projectionUG60_17_17_7_1 88 26 42 63860 312970 = (132672, 1726206) := by decide +kernel
private theorem projectionUG60_17_17_7_1_2 : pluckerChunk 60 17 17 7 77 1 9 cML_projectionUG60_17_17_7_1 rIL_projectionUG60_17_17_7_1 88 26 16 132672 1726206 = (146264, 2291984) := by decide +kernel
private theorem projectionUG60_17_17_7_1_3 : pluckerChunk 60 17 17 7 77 1 9 cML_projectionUG60_17_17_7_1 rIL_projectionUG60_17_17_7_1 88 16 0 146264 2291984 = (146264, 2291984) := by decide +kernel
theorem projectionUG60_17_17_7_1 : pluckerUGFast 60 17 17 7 77 1 = (146264, 2291984) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG60_17_17_7_1 root_projectionUG60_17_17_7_1 cm_projectionUG60_17_17_7_1 rl_projectionUG60_17_17_7_1
  rw [show 17 + 77 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_17_17_7_1_0]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_17_17_7_1_1]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_17_17_7_1_2]
  exact projectionUG60_17_17_7_1_3
private def cML_projectionUG60_17_17_7_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_projectionUG60_17_17_7_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem cMF_projectionUG60_17_17_7_2 : cFastB 17 17 7 77 17 17 = 88 := by decide +kernel
private theorem root_projectionUG60_17_17_7_2 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_projectionUG60_17_17_7_2 : buildCMid 17 17 7 77 (nmin (60 + 1) 17) 0 = cML_projectionUG60_17_17_7_2 := by decide +kernel
private theorem rl_projectionUG60_17_17_7_2 : buildRInf 2 88 200 1 = rIL_projectionUG60_17_17_7_2 := by decide +kernel
private theorem projectionUG60_17_17_7_2_0 : pluckerChunk 60 17 17 7 77 2 9 cML_projectionUG60_17_17_7_2 rIL_projectionUG60_17_17_7_2 88 26 68 0 0 = (62203, 381146) := by decide +kernel
private theorem projectionUG60_17_17_7_2_1 : pluckerChunk 60 17 17 7 77 2 9 cML_projectionUG60_17_17_7_2 rIL_projectionUG60_17_17_7_2 88 26 42 62203 381146 = (126444, 1822467) := by decide +kernel
private theorem projectionUG60_17_17_7_2_2 : pluckerChunk 60 17 17 7 77 2 9 cML_projectionUG60_17_17_7_2 rIL_projectionUG60_17_17_7_2 88 26 16 126444 1822467 = (137070, 2280359) := by decide +kernel
private theorem projectionUG60_17_17_7_2_3 : pluckerChunk 60 17 17 7 77 2 9 cML_projectionUG60_17_17_7_2 rIL_projectionUG60_17_17_7_2 88 16 0 137070 2280359 = (137070, 2280359) := by decide +kernel
theorem projectionUG60_17_17_7_2 : pluckerUGFast 60 17 17 7 77 2 = (137070, 2280359) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG60_17_17_7_2 root_projectionUG60_17_17_7_2 cm_projectionUG60_17_17_7_2 rl_projectionUG60_17_17_7_2
  rw [show 17 + 77 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_17_17_7_2_0]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_17_17_7_2_1]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_17_17_7_2_2]
  exact projectionUG60_17_17_7_2_3
private def cML_projectionUG60_17_17_7_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_projectionUG60_17_17_7_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80]
private theorem cMF_projectionUG60_17_17_7_4 : cFastB 17 17 7 77 17 17 = 88 := by decide +kernel
private theorem root_projectionUG60_17_17_7_4 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_projectionUG60_17_17_7_4 : buildCMid 17 17 7 77 (nmin (60 + 1) 17) 0 = cML_projectionUG60_17_17_7_4 := by decide +kernel
private theorem rl_projectionUG60_17_17_7_4 : buildRInf 4 88 200 1 = rIL_projectionUG60_17_17_7_4 := by decide +kernel
private theorem projectionUG60_17_17_7_4_0 : pluckerChunk 60 17 17 7 77 4 9 cML_projectionUG60_17_17_7_4 rIL_projectionUG60_17_17_7_4 88 26 68 0 0 = (59090, 498816) := by decide +kernel
private theorem projectionUG60_17_17_7_4_1 : pluckerChunk 60 17 17 7 77 4 9 cML_projectionUG60_17_17_7_4 rIL_projectionUG60_17_17_7_4 88 26 42 59090 498816 = (116056, 1948394) := by decide +kernel
private theorem projectionUG60_17_17_7_4_2 : pluckerChunk 60 17 17 7 77 4 9 cML_projectionUG60_17_17_7_4 rIL_projectionUG60_17_17_7_4 88 26 16 116056 1948394 = (122714, 2251180) := by decide +kernel
private theorem projectionUG60_17_17_7_4_3 : pluckerChunk 60 17 17 7 77 4 9 cML_projectionUG60_17_17_7_4 rIL_projectionUG60_17_17_7_4 88 16 0 122714 2251180 = (122714, 2251180) := by decide +kernel
theorem projectionUG60_17_17_7_4 : pluckerUGFast 60 17 17 7 77 4 = (122714, 2251180) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG60_17_17_7_4 root_projectionUG60_17_17_7_4 cm_projectionUG60_17_17_7_4 rl_projectionUG60_17_17_7_4
  rw [show 17 + 77 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_17_17_7_4_0]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_17_17_7_4_1]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_17_17_7_4_2]
  exact projectionUG60_17_17_7_4_3
private def cML_projectionUG60_17_17_7_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_projectionUG60_17_17_7_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87]
private theorem cMF_projectionUG60_17_17_7_5 : cFastB 17 17 7 77 17 17 = 88 := by decide +kernel
private theorem root_projectionUG60_17_17_7_5 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_projectionUG60_17_17_7_5 : buildCMid 17 17 7 77 (nmin (60 + 1) 17) 0 = cML_projectionUG60_17_17_7_5 := by decide +kernel
private theorem rl_projectionUG60_17_17_7_5 : buildRInf 5 88 200 1 = rIL_projectionUG60_17_17_7_5 := by decide +kernel
private theorem projectionUG60_17_17_7_5_0 : pluckerChunk 60 17 17 7 77 5 9 cML_projectionUG60_17_17_7_5 rIL_projectionUG60_17_17_7_5 88 26 68 0 0 = (57612, 549940) := by decide +kernel
private theorem projectionUG60_17_17_7_5_1 : pluckerChunk 60 17 17 7 77 5 9 cML_projectionUG60_17_17_7_5 rIL_projectionUG60_17_17_7_5 88 26 42 57612 549940 = (111562, 1988858) := by decide +kernel
private theorem projectionUG60_17_17_7_5_2 : pluckerChunk 60 17 17 7 77 5 9 cML_projectionUG60_17_17_7_5 rIL_projectionUG60_17_17_7_5 88 26 16 111562 1988858 = (116853, 2234826) := by decide +kernel
private theorem projectionUG60_17_17_7_5_3 : pluckerChunk 60 17 17 7 77 5 9 cML_projectionUG60_17_17_7_5 rIL_projectionUG60_17_17_7_5 88 16 0 116853 2234826 = (116853, 2234826) := by decide +kernel
theorem projectionUG60_17_17_7_5 : pluckerUGFast 60 17 17 7 77 5 = (116853, 2234826) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG60_17_17_7_5 root_projectionUG60_17_17_7_5 cm_projectionUG60_17_17_7_5 rl_projectionUG60_17_17_7_5
  rw [show 17 + 77 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_17_17_7_5_0]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_17_17_7_5_1]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_17_17_7_5_2]
  exact projectionUG60_17_17_7_5_3
theorem projectionStats60_18_18_7 : triStatsFast 60 18 18 7 = (4992, 171400, 56384) := by decide +kernel

private theorem projectionRank44_60_18_18_7_0 : triRankChunk 44 18 18 7 61 0 0 = 65271 := by decide +kernel
theorem projectionRank44_60_18_18_7 : triRankFastB 44 60 18 18 7 = 65271 := by
  apply triRankFastB_of_chunk
  exact projectionRank44_60_18_18_7_0
private def cML_projectionUG60_18_18_7_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_projectionUG60_18_18_7_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_projectionUG60_18_18_7_0 : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_projectionUG60_18_18_7_0 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_projectionUG60_18_18_7_0 : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_projectionUG60_18_18_7_0 := by decide +kernel
private theorem rl_projectionUG60_18_18_7_0 : buildRInf 0 96 200 1 = rIL_projectionUG60_18_18_7_0 := by decide +kernel
private theorem projectionUG60_18_18_7_0_0 : pluckerChunk 60 18 18 7 78 0 9 cML_projectionUG60_18_18_7_0 rIL_projectionUG60_18_18_7_0 96 26 70 0 0 = (68546, 239389) := by decide +kernel
private theorem projectionUG60_18_18_7_0_1 : pluckerChunk 60 18 18 7 78 0 9 cML_projectionUG60_18_18_7_0 rIL_projectionUG60_18_18_7_0 96 26 44 68546 239389 = (150859, 1666510) := by decide +kernel
private theorem projectionUG60_18_18_7_0_2 : pluckerChunk 60 18 18 7 78 0 9 cML_projectionUG60_18_18_7_0 rIL_projectionUG60_18_18_7_0 96 26 18 150859 1666510 = (171250, 2463168) := by decide +kernel
private theorem projectionUG60_18_18_7_0_3 : pluckerChunk 60 18 18 7 78 0 9 cML_projectionUG60_18_18_7_0 rIL_projectionUG60_18_18_7_0 96 18 0 171250 2463168 = (171250, 2463168) := by decide +kernel
theorem projectionUG60_18_18_7_0 : pluckerUGFast 60 18 18 7 78 0 = (171250, 2463168) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG60_18_18_7_0 root_projectionUG60_18_18_7_0 cm_projectionUG60_18_18_7_0 rl_projectionUG60_18_18_7_0
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_18_18_7_0_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_18_18_7_0_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_18_18_7_0_2]
  exact projectionUG60_18_18_7_0_3
private def cML_projectionUG60_18_18_7_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_projectionUG60_18_18_7_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_projectionUG60_18_18_7_1 : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_projectionUG60_18_18_7_1 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_projectionUG60_18_18_7_1 : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_projectionUG60_18_18_7_1 := by decide +kernel
private theorem rl_projectionUG60_18_18_7_1 : buildRInf 1 96 200 1 = rIL_projectionUG60_18_18_7_1 := by decide +kernel
private theorem projectionUG60_18_18_7_1_0 : pluckerChunk 60 18 18 7 78 1 9 cML_projectionUG60_18_18_7_1 rIL_projectionUG60_18_18_7_1 96 26 70 0 0 = (66835, 314362) := by decide +kernel
private theorem projectionUG60_18_18_7_1_1 : pluckerChunk 60 18 18 7 78 1 9 cML_projectionUG60_18_18_7_1 rIL_projectionUG60_18_18_7_1 96 26 44 66835 314362 = (143176, 1809293) := by decide +kernel
private theorem projectionUG60_18_18_7_1_2 : pluckerChunk 60 18 18 7 78 1 9 cML_projectionUG60_18_18_7_1 rIL_projectionUG60_18_18_7_1 96 26 18 143176 1809293 = (158976, 2454306) := by decide +kernel
private theorem projectionUG60_18_18_7_1_3 : pluckerChunk 60 18 18 7 78 1 9 cML_projectionUG60_18_18_7_1 rIL_projectionUG60_18_18_7_1 96 18 0 158976 2454306 = (158976, 2454306) := by decide +kernel
theorem projectionUG60_18_18_7_1 : pluckerUGFast 60 18 18 7 78 1 = (158976, 2454306) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG60_18_18_7_1 root_projectionUG60_18_18_7_1 cm_projectionUG60_18_18_7_1 rl_projectionUG60_18_18_7_1
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_18_18_7_1_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_18_18_7_1_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_18_18_7_1_2]
  exact projectionUG60_18_18_7_1_3
private def cML_projectionUG60_18_18_7_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_projectionUG60_18_18_7_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91]
private theorem cMF_projectionUG60_18_18_7_2 : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_projectionUG60_18_18_7_2 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_projectionUG60_18_18_7_2 : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_projectionUG60_18_18_7_2 := by decide +kernel
private theorem rl_projectionUG60_18_18_7_2 : buildRInf 2 96 200 1 = rIL_projectionUG60_18_18_7_2 := by decide +kernel
private theorem projectionUG60_18_18_7_2_0 : pluckerChunk 60 18 18 7 78 2 9 cML_projectionUG60_18_18_7_2 rIL_projectionUG60_18_18_7_2 96 26 70 0 0 = (65167, 383609) := by decide +kernel
private theorem projectionUG60_18_18_7_2_1 : pluckerChunk 60 18 18 7 78 2 9 cML_projectionUG60_18_18_7_2 rIL_projectionUG60_18_18_7_2 96 26 44 65167 383609 = (136482, 1916218) := by decide +kernel
private theorem projectionUG60_18_18_7_2_2 : pluckerChunk 60 18 18 7 78 2 9 cML_projectionUG60_18_18_7_2 rIL_projectionUG60_18_18_7_2 96 26 18 136482 1916218 = (148893, 2441401) := by decide +kernel
private theorem projectionUG60_18_18_7_2_3 : pluckerChunk 60 18 18 7 78 2 9 cML_projectionUG60_18_18_7_2 rIL_projectionUG60_18_18_7_2 96 18 0 148893 2441401 = (148893, 2441401) := by decide +kernel
theorem projectionUG60_18_18_7_2 : pluckerUGFast 60 18 18 7 78 2 = (148893, 2441401) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG60_18_18_7_2 root_projectionUG60_18_18_7_2 cm_projectionUG60_18_18_7_2 rl_projectionUG60_18_18_7_2
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_18_18_7_2_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_18_18_7_2_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_18_18_7_2_2]
  exact projectionUG60_18_18_7_2_3
private def cML_projectionUG60_18_18_7_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_projectionUG60_18_18_7_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91]
private theorem cMF_projectionUG60_18_18_7_4 : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_projectionUG60_18_18_7_4 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_projectionUG60_18_18_7_4 : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_projectionUG60_18_18_7_4 := by decide +kernel
private theorem rl_projectionUG60_18_18_7_4 : buildRInf 4 96 200 1 = rIL_projectionUG60_18_18_7_4 := by decide +kernel
private theorem projectionUG60_18_18_7_4_0 : pluckerChunk 60 18 18 7 78 4 9 cML_projectionUG60_18_18_7_4 rIL_projectionUG60_18_18_7_4 96 26 70 0 0 = (61987, 505103) := by decide +kernel
private theorem projectionUG60_18_18_7_4_1 : pluckerChunk 60 18 18 7 78 4 9 cML_projectionUG60_18_18_7_4 rIL_projectionUG60_18_18_7_4 96 26 44 61987 505103 = (125219, 2058057) := by decide +kernel
private theorem projectionUG60_18_18_7_4_2 : pluckerChunk 60 18 18 7 78 4 9 cML_projectionUG60_18_18_7_4 rIL_projectionUG60_18_18_7_4 96 26 18 125219 2058057 = (133050, 2408576) := by decide +kernel
private theorem projectionUG60_18_18_7_4_3 : pluckerChunk 60 18 18 7 78 4 9 cML_projectionUG60_18_18_7_4 rIL_projectionUG60_18_18_7_4 96 18 0 133050 2408576 = (133050, 2408576) := by decide +kernel
theorem projectionUG60_18_18_7_4 : pluckerUGFast 60 18 18 7 78 4 = (133050, 2408576) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG60_18_18_7_4 root_projectionUG60_18_18_7_4 cm_projectionUG60_18_18_7_4 rl_projectionUG60_18_18_7_4
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_18_18_7_4_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_18_18_7_4_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_18_18_7_4_2]
  exact projectionUG60_18_18_7_4_3
private def cML_projectionUG60_18_18_7_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_projectionUG60_18_18_7_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem cMF_projectionUG60_18_18_7_6 : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_projectionUG60_18_18_7_6 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_projectionUG60_18_18_7_6 : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_projectionUG60_18_18_7_6 := by decide +kernel
private theorem rl_projectionUG60_18_18_7_6 : buildRInf 6 96 200 1 = rIL_projectionUG60_18_18_7_6 := by decide +kernel
private theorem projectionUG60_18_18_7_6_0 : pluckerChunk 60 18 18 7 78 6 9 cML_projectionUG60_18_18_7_6 rIL_projectionUG60_18_18_7_6 96 26 70 0 0 = (58969, 607819) := by decide +kernel
private theorem projectionUG60_18_18_7_6_1 : pluckerChunk 60 18 18 7 78 6 9 cML_projectionUG60_18_18_7_6 rIL_projectionUG60_18_18_7_6 96 26 44 58969 607819 = (115805, 2139089) := by decide +kernel
private theorem projectionUG60_18_18_7_6_2 : pluckerChunk 60 18 18 7 78 6 9 cML_projectionUG60_18_18_7_6 rIL_projectionUG60_18_18_7_6 96 26 18 115805 2139089 = (120790, 2372201) := by decide +kernel
private theorem projectionUG60_18_18_7_6_3 : pluckerChunk 60 18 18 7 78 6 9 cML_projectionUG60_18_18_7_6 rIL_projectionUG60_18_18_7_6 96 18 0 120790 2372201 = (120790, 2372201) := by decide +kernel
theorem projectionUG60_18_18_7_6 : pluckerUGFast 60 18 18 7 78 6 = (120790, 2372201) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG60_18_18_7_6 root_projectionUG60_18_18_7_6 cm_projectionUG60_18_18_7_6 rl_projectionUG60_18_18_7_6
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_18_18_7_6_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_18_18_7_6_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_18_18_7_6_2]
  exact projectionUG60_18_18_7_6_3
private def cML_projectionUG60_18_18_7_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_projectionUG60_18_18_7_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88]
private theorem cMF_projectionUG60_18_18_7_8 : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_projectionUG60_18_18_7_8 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_projectionUG60_18_18_7_8 : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_projectionUG60_18_18_7_8 := by decide +kernel
private theorem rl_projectionUG60_18_18_7_8 : buildRInf 8 96 200 1 = rIL_projectionUG60_18_18_7_8 := by decide +kernel
private theorem projectionUG60_18_18_7_8_0 : pluckerChunk 60 18 18 7 78 8 9 cML_projectionUG60_18_18_7_8 rIL_projectionUG60_18_18_7_8 96 26 70 0 0 = (56099, 694033) := by decide +kernel
private theorem projectionUG60_18_18_7_8_1 : pluckerChunk 60 18 18 7 78 8 9 cML_projectionUG60_18_18_7_8 rIL_projectionUG60_18_18_7_8 96 26 44 56099 694033 = (107449, 2179335) := by decide +kernel
private theorem projectionUG60_18_18_7_8_2 : pluckerChunk 60 18 18 7 78 8 9 cML_projectionUG60_18_18_7_8 rIL_projectionUG60_18_18_7_8 96 26 18 107449 2179335 = (110552, 2329958) := by decide +kernel
private theorem projectionUG60_18_18_7_8_3 : pluckerChunk 60 18 18 7 78 8 9 cML_projectionUG60_18_18_7_8 rIL_projectionUG60_18_18_7_8 96 18 0 110552 2329958 = (110552, 2329958) := by decide +kernel
theorem projectionUG60_18_18_7_8 : pluckerUGFast 60 18 18 7 78 8 = (110552, 2329958) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG60_18_18_7_8 root_projectionUG60_18_18_7_8 cm_projectionUG60_18_18_7_8 rl_projectionUG60_18_18_7_8
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_18_18_7_8_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_18_18_7_8_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG60_18_18_7_8_2]
  exact projectionUG60_18_18_7_8_3
theorem projectionStats62_17_17_5 : triStatsFast 62 17 17 5 = (4251, 149188, 43534) := by decide +kernel

private theorem projectionRank45_62_17_17_5_0 : triRankChunk 45 17 17 5 63 0 0 = 57030 := by decide +kernel
theorem projectionRank45_62_17_17_5 : triRankFastB 45 62 17 17 5 = 57030 := by
  apply triRankFastB_of_chunk
  exact projectionRank45_62_17_17_5_0
private def cML_projectionUG62_17_17_5_1 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 68, 72, 75, 77]
private def rIL_projectionUG62_17_17_5_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_projectionUG62_17_17_5_1 : cFastB 17 17 5 79 17 17 = 78 := by decide +kernel
private theorem root_projectionUG62_17_17_5_1 : Nat.sqrt 78 = 8 := by decide +kernel
private theorem cm_projectionUG62_17_17_5_1 : buildCMid 17 17 5 79 (nmin (62 + 1) 17) 0 = cML_projectionUG62_17_17_5_1 := by decide +kernel
private theorem rl_projectionUG62_17_17_5_1 : buildRInf 1 78 200 1 = rIL_projectionUG62_17_17_5_1 := by decide +kernel
private theorem projectionUG62_17_17_5_1_0 : pluckerChunk 62 17 17 5 79 1 8 cML_projectionUG62_17_17_5_1 rIL_projectionUG62_17_17_5_1 78 26 70 0 0 = (60605, 315460) := by decide +kernel
private theorem projectionUG62_17_17_5_1_1 : pluckerChunk 62 17 17 5 79 1 8 cML_projectionUG62_17_17_5_1 rIL_projectionUG62_17_17_5_1 78 26 44 60605 315460 = (124238, 1675045) := by decide +kernel
private theorem projectionUG62_17_17_5_1_2 : pluckerChunk 62 17 17 5 79 1 8 cML_projectionUG62_17_17_5_1 rIL_projectionUG62_17_17_5_1 78 26 18 124238 1675045 = (137989, 2264310) := by decide +kernel
private theorem projectionUG62_17_17_5_1_3 : pluckerChunk 62 17 17 5 79 1 8 cML_projectionUG62_17_17_5_1 rIL_projectionUG62_17_17_5_1 78 18 0 137989 2264310 = (137989, 2264310) := by decide +kernel
theorem projectionUG62_17_17_5_1 : pluckerUGFast 62 17 17 5 79 1 = (137989, 2264310) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG62_17_17_5_1 root_projectionUG62_17_17_5_1 cm_projectionUG62_17_17_5_1 rl_projectionUG62_17_17_5_1
  rw [show 17 + 79 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG62_17_17_5_1_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG62_17_17_5_1_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG62_17_17_5_1_2]
  exact projectionUG62_17_17_5_1_3
private def cML_projectionUG62_17_17_5_2 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 68, 72, 75, 77]
private def rIL_projectionUG62_17_17_5_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72]
private theorem cMF_projectionUG62_17_17_5_2 : cFastB 17 17 5 79 17 17 = 78 := by decide +kernel
private theorem root_projectionUG62_17_17_5_2 : Nat.sqrt 78 = 8 := by decide +kernel
private theorem cm_projectionUG62_17_17_5_2 : buildCMid 17 17 5 79 (nmin (62 + 1) 17) 0 = cML_projectionUG62_17_17_5_2 := by decide +kernel
private theorem rl_projectionUG62_17_17_5_2 : buildRInf 2 78 200 1 = rIL_projectionUG62_17_17_5_2 := by decide +kernel
private theorem projectionUG62_17_17_5_2_0 : pluckerChunk 62 17 17 5 79 2 8 cML_projectionUG62_17_17_5_2 rIL_projectionUG62_17_17_5_2 78 26 70 0 0 = (59098, 379592) := by decide +kernel
private theorem projectionUG62_17_17_5_2_1 : pluckerChunk 62 17 17 5 79 2 8 cML_projectionUG62_17_17_5_2 rIL_projectionUG62_17_17_5_2 78 26 44 59098 379592 = (118767, 1766245) := by decide +kernel
private theorem projectionUG62_17_17_5_2_2 : pluckerChunk 62 17 17 5 79 2 8 cML_projectionUG62_17_17_5_2 rIL_projectionUG62_17_17_5_2 78 26 18 118767 1766245 = (129759, 2252934) := by decide +kernel
private theorem projectionUG62_17_17_5_2_3 : pluckerChunk 62 17 17 5 79 2 8 cML_projectionUG62_17_17_5_2 rIL_projectionUG62_17_17_5_2 78 18 0 129759 2252934 = (129759, 2252934) := by decide +kernel
theorem projectionUG62_17_17_5_2 : pluckerUGFast 62 17 17 5 79 2 = (129759, 2252934) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG62_17_17_5_2 root_projectionUG62_17_17_5_2 cm_projectionUG62_17_17_5_2 rl_projectionUG62_17_17_5_2
  rw [show 17 + 79 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG62_17_17_5_2_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG62_17_17_5_2_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG62_17_17_5_2_2]
  exact projectionUG62_17_17_5_2_3
private def cML_projectionUG62_17_17_5_5 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 68, 72, 75, 77]
private def rIL_projectionUG62_17_17_5_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem cMF_projectionUG62_17_17_5_5 : cFastB 17 17 5 79 17 17 = 78 := by decide +kernel
private theorem root_projectionUG62_17_17_5_5 : Nat.sqrt 78 = 8 := by decide +kernel
private theorem cm_projectionUG62_17_17_5_5 : buildCMid 17 17 5 79 (nmin (62 + 1) 17) 0 = cML_projectionUG62_17_17_5_5 := by decide +kernel
private theorem rl_projectionUG62_17_17_5_5 : buildRInf 5 78 200 1 = rIL_projectionUG62_17_17_5_5 := by decide +kernel
private theorem projectionUG62_17_17_5_5_0 : pluckerChunk 62 17 17 5 79 5 8 cML_projectionUG62_17_17_5_5 rIL_projectionUG62_17_17_5_5 78 26 70 0 0 = (54939, 538805) := by decide +kernel
private theorem projectionUG62_17_17_5_5_1 : pluckerChunk 62 17 17 5 79 5 8 cML_projectionUG62_17_17_5_5 rIL_projectionUG62_17_17_5_5 78 26 44 54939 538805 = (105769, 1930624) := by decide +kernel
private theorem projectionUG62_17_17_5_5_2 : pluckerChunk 62 17 17 5 79 5 8 cML_projectionUG62_17_17_5_5 rIL_projectionUG62_17_17_5_5 78 26 18 105769 1930624 = (111721, 2213637) := by decide +kernel
private theorem projectionUG62_17_17_5_5_3 : pluckerChunk 62 17 17 5 79 5 8 cML_projectionUG62_17_17_5_5 rIL_projectionUG62_17_17_5_5 78 18 0 111721 2213637 = (111721, 2213637) := by decide +kernel
theorem projectionUG62_17_17_5_5 : pluckerUGFast 62 17 17 5 79 5 = (111721, 2213637) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG62_17_17_5_5 root_projectionUG62_17_17_5_5 cm_projectionUG62_17_17_5_5 rl_projectionUG62_17_17_5_5
  rw [show 17 + 79 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG62_17_17_5_5_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG62_17_17_5_5_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG62_17_17_5_5_2]
  exact projectionUG62_17_17_5_5_3

end Koala7000.MiddleBanks
