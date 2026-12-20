import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part6
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats62_17_17_6 : triStatsFast 62 17 17 6 = (4578, 160706, 48258) := by decide +kernel

private theorem projectionRank45_62_17_17_6_0 : triRankChunk 45 17 17 6 63 0 0 = 61306 := by decide +kernel
theorem projectionRank45_62_17_17_6 : triRankFastB 45 62 17 17 6 = 61306 := by
  apply triRankFastB_of_chunk
  exact projectionRank45_62_17_17_6_0
private def cML_projectionUG62_17_17_6_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_projectionUG62_17_17_6_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_projectionUG62_17_17_6_0 : cFastB 17 17 6 79 17 17 = 84 := by decide +kernel
private theorem root_projectionUG62_17_17_6_0 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_projectionUG62_17_17_6_0 : buildCMid 17 17 6 79 (nmin (62 + 1) 17) 0 = cML_projectionUG62_17_17_6_0 := by decide +kernel
private theorem rl_projectionUG62_17_17_6_0 : buildRInf 0 84 200 1 = rIL_projectionUG62_17_17_6_0 := by decide +kernel
private theorem projectionUG62_17_17_6_0_0 : pluckerChunk 62 17 17 6 79 0 9 cML_projectionUG62_17_17_6_0 rIL_projectionUG62_17_17_6_0 84 26 70 0 0 = (65926, 246980) := by decide +kernel
private theorem projectionUG62_17_17_6_0_1 : pluckerChunk 62 17 17 6 79 0 9 cML_projectionUG62_17_17_6_0 rIL_projectionUG62_17_17_6_0 84 26 44 65926 246980 = (140608, 1640547) := by decide +kernel
private theorem projectionUG62_17_17_6_0_2 : pluckerChunk 62 17 17 6 79 0 9 cML_projectionUG62_17_17_6_0 rIL_projectionUG62_17_17_6_0 84 26 18 140608 1640547 = (160342, 2444874) := by decide +kernel
private theorem projectionUG62_17_17_6_0_3 : pluckerChunk 62 17 17 6 79 0 9 cML_projectionUG62_17_17_6_0 rIL_projectionUG62_17_17_6_0 84 18 0 160342 2444874 = (160345, 2445058) := by decide +kernel
theorem projectionUG62_17_17_6_0 : pluckerUGFast 62 17 17 6 79 0 = (160345, 2445058) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG62_17_17_6_0 root_projectionUG62_17_17_6_0 cm_projectionUG62_17_17_6_0 rl_projectionUG62_17_17_6_0
  rw [show 17 + 79 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG62_17_17_6_0_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG62_17_17_6_0_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG62_17_17_6_0_2]
  exact projectionUG62_17_17_6_0_3
private def cML_projectionUG62_17_17_6_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_projectionUG62_17_17_6_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem cMF_projectionUG62_17_17_6_1 : cFastB 17 17 6 79 17 17 = 84 := by decide +kernel
private theorem root_projectionUG62_17_17_6_1 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_projectionUG62_17_17_6_1 : buildCMid 17 17 6 79 (nmin (62 + 1) 17) 0 = cML_projectionUG62_17_17_6_1 := by decide +kernel
private theorem rl_projectionUG62_17_17_6_1 : buildRInf 1 84 200 1 = rIL_projectionUG62_17_17_6_1 := by decide +kernel
private theorem projectionUG62_17_17_6_1_0 : pluckerChunk 62 17 17 6 79 1 9 cML_projectionUG62_17_17_6_1 rIL_projectionUG62_17_17_6_1 84 26 70 0 0 = (64255, 322703) := by decide +kernel
private theorem projectionUG62_17_17_6_1_1 : pluckerChunk 62 17 17 6 79 1 9 cML_projectionUG62_17_17_6_1 rIL_projectionUG62_17_17_6_1 84 26 44 64255 322703 = (133723, 1776536) := by decide +kernel
private theorem projectionUG62_17_17_6_1_2 : pluckerChunk 62 17 17 6 79 1 9 cML_projectionUG62_17_17_6_1 rIL_projectionUG62_17_17_6_1 84 26 18 133723 1776536 = (149274, 2437113) := by decide +kernel
private theorem projectionUG62_17_17_6_1_3 : pluckerChunk 62 17 17 6 79 1 9 cML_projectionUG62_17_17_6_1 rIL_projectionUG62_17_17_6_1 84 18 0 149274 2437113 = (149274, 2437113) := by decide +kernel
theorem projectionUG62_17_17_6_1 : pluckerUGFast 62 17 17 6 79 1 = (149274, 2437113) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG62_17_17_6_1 root_projectionUG62_17_17_6_1 cm_projectionUG62_17_17_6_1 rl_projectionUG62_17_17_6_1
  rw [show 17 + 79 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG62_17_17_6_1_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG62_17_17_6_1_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG62_17_17_6_1_2]
  exact projectionUG62_17_17_6_1_3
private def cML_projectionUG62_17_17_6_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_projectionUG62_17_17_6_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81]
private theorem cMF_projectionUG62_17_17_6_6 : cFastB 17 17 6 79 17 17 = 84 := by decide +kernel
private theorem root_projectionUG62_17_17_6_6 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_projectionUG62_17_17_6_6 : buildCMid 17 17 6 79 (nmin (62 + 1) 17) 0 = cML_projectionUG62_17_17_6_6 := by decide +kernel
private theorem rl_projectionUG62_17_17_6_6 : buildRInf 6 84 200 1 = rIL_projectionUG62_17_17_6_6 := by decide +kernel
private theorem projectionUG62_17_17_6_6_0 : pluckerChunk 62 17 17 6 79 6 9 cML_projectionUG62_17_17_6_6 rIL_projectionUG62_17_17_6_6 84 26 70 0 0 = (56864, 609155) := by decide +kernel
private theorem projectionUG62_17_17_6_6_1 : pluckerChunk 62 17 17 6 79 6 9 cML_projectionUG62_17_17_6_6 rIL_projectionUG62_17_17_6_6 84 26 44 56864 609155 = (109722, 2097057) := by decide +kernel
private theorem projectionUG62_17_17_6_6_2 : pluckerChunk 62 17 17 6 79 6 9 cML_projectionUG62_17_17_6_6 rIL_projectionUG62_17_17_6_6 84 26 18 109722 2097057 = (115287, 2364827) := by decide +kernel
private theorem projectionUG62_17_17_6_6_3 : pluckerChunk 62 17 17 6 79 6 9 cML_projectionUG62_17_17_6_6 rIL_projectionUG62_17_17_6_6 84 18 0 115287 2364827 = (115287, 2364827) := by decide +kernel
theorem projectionUG62_17_17_6_6 : pluckerUGFast 62 17 17 6 79 6 = (115287, 2364827) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG62_17_17_6_6 root_projectionUG62_17_17_6_6 cm_projectionUG62_17_17_6_6 rl_projectionUG62_17_17_6_6
  rw [show 17 + 79 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG62_17_17_6_6_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG62_17_17_6_6_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG62_17_17_6_6_2]
  exact projectionUG62_17_17_6_6_3
theorem projectionStats63_17_17_6 : triStatsFast 63 17 17 6 = (4662, 165998, 49168) := by decide +kernel

private theorem projectionRank46_63_17_17_6_0 : triRankChunk 46 17 17 6 64 0 0 = 64456 := by decide +kernel
theorem projectionRank46_63_17_17_6 : triRankFastB 46 63 17 17 6 = 64456 := by
  apply triRankFastB_of_chunk
  exact projectionRank46_63_17_17_6_0
private def cML_projectionUG63_17_17_6_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_projectionUG63_17_17_6_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_projectionUG63_17_17_6_0 : cFastB 17 17 6 80 17 17 = 84 := by decide +kernel
private theorem root_projectionUG63_17_17_6_0 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_projectionUG63_17_17_6_0 : buildCMid 17 17 6 80 (nmin (63 + 1) 17) 0 = cML_projectionUG63_17_17_6_0 := by decide +kernel
private theorem rl_projectionUG63_17_17_6_0 : buildRInf 0 84 200 1 = rIL_projectionUG63_17_17_6_0 := by decide +kernel
private theorem projectionUG63_17_17_6_0_0 : pluckerChunk 63 17 17 6 80 0 9 cML_projectionUG63_17_17_6_0 rIL_projectionUG63_17_17_6_0 84 26 71 0 0 = (67200, 251824) := by decide +kernel
private theorem projectionUG63_17_17_6_0_1 : pluckerChunk 63 17 17 6 80 0 9 cML_projectionUG63_17_17_6_0 rIL_projectionUG63_17_17_6_0 84 26 45 67200 251824 = (144066, 1689737) := by decide +kernel
private theorem projectionUG63_17_17_6_0_2 : pluckerChunk 63 17 17 6 80 0 9 cML_projectionUG63_17_17_6_0 rIL_projectionUG63_17_17_6_0 84 26 19 144066 1689737 = (165612, 2574426) := by decide +kernel
private theorem projectionUG63_17_17_6_0_3 : pluckerChunk 63 17 17 6 80 0 9 cML_projectionUG63_17_17_6_0 rIL_projectionUG63_17_17_6_0 84 19 0 165612 2574426 = (165630, 2575525) := by decide +kernel
theorem projectionUG63_17_17_6_0 : pluckerUGFast 63 17 17 6 80 0 = (165630, 2575525) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG63_17_17_6_0 root_projectionUG63_17_17_6_0 cm_projectionUG63_17_17_6_0 rl_projectionUG63_17_17_6_0
  rw [show 17 + 80 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_17_17_6_0_0]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_17_17_6_0_1]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_17_17_6_0_2]
  exact projectionUG63_17_17_6_0_3
private def cML_projectionUG63_17_17_6_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_projectionUG63_17_17_6_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem cMF_projectionUG63_17_17_6_1 : cFastB 17 17 6 80 17 17 = 84 := by decide +kernel
private theorem root_projectionUG63_17_17_6_1 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_projectionUG63_17_17_6_1 : buildCMid 17 17 6 80 (nmin (63 + 1) 17) 0 = cML_projectionUG63_17_17_6_1 := by decide +kernel
private theorem rl_projectionUG63_17_17_6_1 : buildRInf 1 84 200 1 = rIL_projectionUG63_17_17_6_1 := by decide +kernel
private theorem projectionUG63_17_17_6_1_0 : pluckerChunk 63 17 17 6 80 1 9 cML_projectionUG63_17_17_6_1 rIL_projectionUG63_17_17_6_1 84 26 71 0 0 = (65529, 329218) := by decide +kernel
private theorem projectionUG63_17_17_6_1_1 : pluckerChunk 63 17 17 6 80 1 9 cML_projectionUG63_17_17_6_1 rIL_projectionUG63_17_17_6_1 84 26 45 65529 329218 = (137181, 1832611) := by decide +kernel
private theorem projectionUG63_17_17_6_1_2 : pluckerChunk 63 17 17 6 80 1 9 cML_projectionUG63_17_17_6_1 rIL_projectionUG63_17_17_6_1 84 26 19 137181 1832611 = (154355, 2567436) := by decide +kernel
private theorem projectionUG63_17_17_6_1_3 : pluckerChunk 63 17 17 6 80 1 9 cML_projectionUG63_17_17_6_1 rIL_projectionUG63_17_17_6_1 84 19 0 154355 2567436 = (154355, 2567436) := by decide +kernel
theorem projectionUG63_17_17_6_1 : pluckerUGFast 63 17 17 6 80 1 = (154355, 2567436) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG63_17_17_6_1 root_projectionUG63_17_17_6_1 cm_projectionUG63_17_17_6_1 rl_projectionUG63_17_17_6_1
  rw [show 17 + 80 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_17_17_6_1_0]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_17_17_6_1_1]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_17_17_6_1_2]
  exact projectionUG63_17_17_6_1_3
private def cML_projectionUG63_17_17_6_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_projectionUG63_17_17_6_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81]
private theorem cMF_projectionUG63_17_17_6_6 : cFastB 17 17 6 80 17 17 = 84 := by decide +kernel
private theorem root_projectionUG63_17_17_6_6 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_projectionUG63_17_17_6_6 : buildCMid 17 17 6 80 (nmin (63 + 1) 17) 0 = cML_projectionUG63_17_17_6_6 := by decide +kernel
private theorem rl_projectionUG63_17_17_6_6 : buildRInf 6 84 200 1 = rIL_projectionUG63_17_17_6_6 := by decide +kernel
private theorem projectionUG63_17_17_6_6_0 : pluckerChunk 63 17 17 6 80 6 9 cML_projectionUG63_17_17_6_6 rIL_projectionUG63_17_17_6_6 84 26 71 0 0 = (58138, 623061) := by decide +kernel
private theorem projectionUG63_17_17_6_6_1 : pluckerChunk 63 17 17 6 80 6 9 cML_projectionUG63_17_17_6_6 rIL_projectionUG63_17_17_6_6 84 26 45 58138 623061 = (113180, 2177133) := by decide +kernel
private theorem projectionUG63_17_17_6_6_2 : pluckerChunk 63 17 17 6 80 6 9 cML_projectionUG63_17_17_6_6 rIL_projectionUG63_17_17_6_6 84 26 19 113180 2177133 = (119728, 2493878) := by decide +kernel
private theorem projectionUG63_17_17_6_6_3 : pluckerChunk 63 17 17 6 80 6 9 cML_projectionUG63_17_17_6_6 rIL_projectionUG63_17_17_6_6 84 19 0 119728 2493878 = (119728, 2493878) := by decide +kernel
theorem projectionUG63_17_17_6_6 : pluckerUGFast 63 17 17 6 80 6 = (119728, 2493878) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG63_17_17_6_6 root_projectionUG63_17_17_6_6 cm_projectionUG63_17_17_6_6 rl_projectionUG63_17_17_6_6
  rw [show 17 + 80 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_17_17_6_6_0]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_17_17_6_6_1]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_17_17_6_6_2]
  exact projectionUG63_17_17_6_6_3
private def cML_projectionUG63_17_17_6_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_projectionUG63_17_17_6_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72]
private theorem cMF_projectionUG63_17_17_6_7 : cFastB 17 17 6 80 17 17 = 84 := by decide +kernel
private theorem root_projectionUG63_17_17_6_7 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_projectionUG63_17_17_6_7 : buildCMid 17 17 6 80 (nmin (63 + 1) 17) 0 = cML_projectionUG63_17_17_6_7 := by decide +kernel
private theorem rl_projectionUG63_17_17_6_7 : buildRInf 7 84 200 1 = rIL_projectionUG63_17_17_6_7 := by decide +kernel
private theorem projectionUG63_17_17_6_7_0 : pluckerChunk 63 17 17 6 80 7 9 cML_projectionUG63_17_17_6_7 rIL_projectionUG63_17_17_6_7 84 26 71 0 0 = (56802, 667806) := by decide +kernel
private theorem projectionUG63_17_17_6_7_1 : pluckerChunk 63 17 17 6 80 7 9 cML_projectionUG63_17_17_6_7 rIL_projectionUG63_17_17_6_7 84 26 45 56802 667806 = (109426, 2207604) := by decide +kernel
private theorem projectionUG63_17_17_6_7_2 : pluckerChunk 63 17 17 6 80 7 9 cML_projectionUG63_17_17_6_7 rIL_projectionUG63_17_17_6_7 84 26 19 109426 2207604 = (114866, 2475329) := by decide +kernel
private theorem projectionUG63_17_17_6_7_3 : pluckerChunk 63 17 17 6 80 7 9 cML_projectionUG63_17_17_6_7 rIL_projectionUG63_17_17_6_7 84 19 0 114866 2475329 = (114866, 2475329) := by decide +kernel
theorem projectionUG63_17_17_6_7 : pluckerUGFast 63 17 17 6 80 7 = (114866, 2475329) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG63_17_17_6_7 root_projectionUG63_17_17_6_7 cm_projectionUG63_17_17_6_7 rl_projectionUG63_17_17_6_7
  rw [show 17 + 80 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_17_17_6_7_0]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_17_17_6_7_1]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_17_17_6_7_2]
  exact projectionUG63_17_17_6_7_3
private def cML_projectionUG63_17_17_6_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_projectionUG63_17_17_6_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74]
private theorem cMF_projectionUG63_17_17_6_8 : cFastB 17 17 6 80 17 17 = 84 := by decide +kernel
private theorem root_projectionUG63_17_17_6_8 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_projectionUG63_17_17_6_8 : buildCMid 17 17 6 80 (nmin (63 + 1) 17) 0 = cML_projectionUG63_17_17_6_8 := by decide +kernel
private theorem rl_projectionUG63_17_17_6_8 : buildRInf 8 84 200 1 = rIL_projectionUG63_17_17_6_8 := by decide +kernel
private theorem projectionUG63_17_17_6_8_0 : pluckerChunk 63 17 17 6 80 8 9 cML_projectionUG63_17_17_6_8 rIL_projectionUG63_17_17_6_8 84 26 71 0 0 = (55505, 708721) := by decide +kernel
private theorem projectionUG63_17_17_6_8_1 : pluckerChunk 63 17 17 6 80 8 9 cML_projectionUG63_17_17_6_8 rIL_projectionUG63_17_17_6_8 84 26 45 55505 708721 = (105867, 2229877) := by decide +kernel
private theorem projectionUG63_17_17_6_8_2 : pluckerChunk 63 17 17 6 80 8 9 cML_projectionUG63_17_17_6_8 rIL_projectionUG63_17_17_6_8 84 26 19 105867 2229877 = (110379, 2455501) := by decide +kernel
private theorem projectionUG63_17_17_6_8_3 : pluckerChunk 63 17 17 6 80 8 9 cML_projectionUG63_17_17_6_8 rIL_projectionUG63_17_17_6_8 84 19 0 110379 2455501 = (110379, 2455501) := by decide +kernel
theorem projectionUG63_17_17_6_8 : pluckerUGFast 63 17 17 6 80 8 = (110379, 2455501) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG63_17_17_6_8 root_projectionUG63_17_17_6_8 cm_projectionUG63_17_17_6_8 rl_projectionUG63_17_17_6_8
  rw [show 17 + 80 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_17_17_6_8_0]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_17_17_6_8_1]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_17_17_6_8_2]
  exact projectionUG63_17_17_6_8_3
private def cML_projectionUG63_17_17_6_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_projectionUG63_17_17_6_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75]
private theorem cMF_projectionUG63_17_17_6_11 : cFastB 17 17 6 80 17 17 = 84 := by decide +kernel
private theorem root_projectionUG63_17_17_6_11 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_projectionUG63_17_17_6_11 : buildCMid 17 17 6 80 (nmin (63 + 1) 17) 0 = cML_projectionUG63_17_17_6_11 := by decide +kernel
private theorem rl_projectionUG63_17_17_6_11 : buildRInf 11 84 200 1 = rIL_projectionUG63_17_17_6_11 := by decide +kernel
private theorem projectionUG63_17_17_6_11_0 : pluckerChunk 63 17 17 6 80 11 9 cML_projectionUG63_17_17_6_11 rIL_projectionUG63_17_17_6_11 84 26 71 0 0 = (51675, 814329) := by decide +kernel
private theorem projectionUG63_17_17_6_11_1 : pluckerChunk 63 17 17 6 80 11 9 cML_projectionUG63_17_17_6_11 rIL_projectionUG63_17_17_6_11 84 26 45 51675 814329 = (95459, 2254053) := by decide +kernel
private theorem projectionUG63_17_17_6_11_2 : pluckerChunk 63 17 17 6 80 11 9 cML_projectionUG63_17_17_6_11 rIL_projectionUG63_17_17_6_11 84 26 19 95459 2254053 = (97804, 2376917) := by decide +kernel
private theorem projectionUG63_17_17_6_11_3 : pluckerChunk 63 17 17 6 80 11 9 cML_projectionUG63_17_17_6_11 rIL_projectionUG63_17_17_6_11 84 19 0 97804 2376917 = (97804, 2376917) := by decide +kernel
theorem projectionUG63_17_17_6_11 : pluckerUGFast 63 17 17 6 80 11 = (97804, 2376917) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG63_17_17_6_11 root_projectionUG63_17_17_6_11 cm_projectionUG63_17_17_6_11 rl_projectionUG63_17_17_6_11
  rw [show 17 + 80 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_17_17_6_11_0]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_17_17_6_11_1]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_17_17_6_11_2]
  exact projectionUG63_17_17_6_11_3
theorem projectionStats63_18_18_6 : triStatsFast 63 18 18 6 = (5005, 179361, 55342) := by decide +kernel

private theorem projectionRank46_63_18_18_6_0 : triRankChunk 46 18 18 6 64 0 0 = 68600 := by decide +kernel
theorem projectionRank46_63_18_18_6 : triRankFastB 46 63 18 18 6 = 68600 := by
  apply triRankFastB_of_chunk
  exact projectionRank46_63_18_18_6_0
private def cML_projectionUG63_18_18_6_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_projectionUG63_18_18_6_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_projectionUG63_18_18_6_0 : cFastB 18 18 6 81 18 18 = 91 := by decide +kernel
private theorem root_projectionUG63_18_18_6_0 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem cm_projectionUG63_18_18_6_0 : buildCMid 18 18 6 81 (nmin (63 + 1) 18) 0 = cML_projectionUG63_18_18_6_0 := by decide +kernel
private theorem rl_projectionUG63_18_18_6_0 : buildRInf 0 91 200 1 = rIL_projectionUG63_18_18_6_0 := by decide +kernel
private theorem projectionUG63_18_18_6_0_0 : pluckerChunk 63 18 18 6 81 0 9 cML_projectionUG63_18_18_6_0 rIL_projectionUG63_18_18_6_0 91 26 73 0 0 = (69944, 252596) := by decide +kernel
private theorem projectionUG63_18_18_6_0_1 : pluckerChunk 63 18 18 6 81 0 9 cML_projectionUG63_18_18_6_0 rIL_projectionUG63_18_18_6_0 91 26 47 69944 252596 = (154259, 1755771) := by decide +kernel
private theorem projectionUG63_18_18_6_0_2 : pluckerChunk 63 18 18 6 81 0 9 cML_projectionUG63_18_18_6_0 rIL_projectionUG63_18_18_6_0 91 26 21 154259 1755771 = (178652, 2738150) := by decide +kernel
private theorem projectionUG63_18_18_6_0_3 : pluckerChunk 63 18 18 6 81 0 9 cML_projectionUG63_18_18_6_0 rIL_projectionUG63_18_18_6_0 91 21 0 178652 2738150 = (178694, 2740680) := by decide +kernel
theorem projectionUG63_18_18_6_0 : pluckerUGFast 63 18 18 6 81 0 = (178694, 2740680) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG63_18_18_6_0 root_projectionUG63_18_18_6_0 cm_projectionUG63_18_18_6_0 rl_projectionUG63_18_18_6_0
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_18_18_6_0_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_18_18_6_0_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_18_18_6_0_2]
  exact projectionUG63_18_18_6_0_3
private def cML_projectionUG63_18_18_6_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_projectionUG63_18_18_6_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_projectionUG63_18_18_6_1 : cFastB 18 18 6 81 18 18 = 91 := by decide +kernel
private theorem root_projectionUG63_18_18_6_1 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem cm_projectionUG63_18_18_6_1 : buildCMid 18 18 6 81 (nmin (63 + 1) 18) 0 = cML_projectionUG63_18_18_6_1 := by decide +kernel
private theorem rl_projectionUG63_18_18_6_1 : buildRInf 1 91 200 1 = rIL_projectionUG63_18_18_6_1 := by decide +kernel
private theorem projectionUG63_18_18_6_1_0 : pluckerChunk 63 18 18 6 81 1 9 cML_projectionUG63_18_18_6_1 rIL_projectionUG63_18_18_6_1 91 26 73 0 0 = (68272, 330530) := by decide +kernel
private theorem projectionUG63_18_18_6_1_1 : pluckerChunk 63 18 18 6 81 1 9 cML_projectionUG63_18_18_6_1 rIL_projectionUG63_18_18_6_1 91 26 47 68272 330530 = (146979, 1910416) := by decide +kernel
private theorem projectionUG63_18_18_6_1_2 : pluckerChunk 63 18 18 6 81 1 9 cML_projectionUG63_18_18_6_1 rIL_projectionUG63_18_18_6_1 91 26 21 146979 1910416 = (166532, 2732166) := by decide +kernel
private theorem projectionUG63_18_18_6_1_3 : pluckerChunk 63 18 18 6 81 1 9 cML_projectionUG63_18_18_6_1 rIL_projectionUG63_18_18_6_1 91 21 0 166532 2732166 = (166532, 2732166) := by decide +kernel
theorem projectionUG63_18_18_6_1 : pluckerUGFast 63 18 18 6 81 1 = (166532, 2732166) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG63_18_18_6_1 root_projectionUG63_18_18_6_1 cm_projectionUG63_18_18_6_1 rl_projectionUG63_18_18_6_1
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_18_18_6_1_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_18_18_6_1_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_18_18_6_1_2]
  exact projectionUG63_18_18_6_1_3
private def cML_projectionUG63_18_18_6_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_projectionUG63_18_18_6_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem cMF_projectionUG63_18_18_6_2 : cFastB 18 18 6 81 18 18 = 91 := by decide +kernel
private theorem root_projectionUG63_18_18_6_2 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem cm_projectionUG63_18_18_6_2 : buildCMid 18 18 6 81 (nmin (63 + 1) 18) 0 = cML_projectionUG63_18_18_6_2 := by decide +kernel
private theorem rl_projectionUG63_18_18_6_2 : buildRInf 2 91 200 1 = rIL_projectionUG63_18_18_6_2 := by decide +kernel
private theorem projectionUG63_18_18_6_2_0 : pluckerChunk 63 18 18 6 81 2 9 cML_projectionUG63_18_18_6_2 rIL_projectionUG63_18_18_6_2 91 26 73 0 0 = (66667, 401577) := by decide +kernel
private theorem projectionUG63_18_18_6_2_1 : pluckerChunk 63 18 18 6 81 2 9 cML_projectionUG63_18_18_6_2 rIL_projectionUG63_18_18_6_2 91 26 47 66667 401577 = (140609, 2028440) := by decide +kernel
private theorem projectionUG63_18_18_6_2_2 : pluckerChunk 63 18 18 6 81 2 9 cML_projectionUG63_18_18_6_2 rIL_projectionUG63_18_18_6_2 91 26 21 140609 2028440 = (156440, 2717071) := by decide +kernel
private theorem projectionUG63_18_18_6_2_3 : pluckerChunk 63 18 18 6 81 2 9 cML_projectionUG63_18_18_6_2 rIL_projectionUG63_18_18_6_2 91 21 0 156440 2717071 = (156440, 2717071) := by decide +kernel
theorem projectionUG63_18_18_6_2 : pluckerUGFast 63 18 18 6 81 2 = (156440, 2717071) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG63_18_18_6_2 root_projectionUG63_18_18_6_2 cm_projectionUG63_18_18_6_2 rl_projectionUG63_18_18_6_2
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_18_18_6_2_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_18_18_6_2_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_18_18_6_2_2]
  exact projectionUG63_18_18_6_2_3
private def cML_projectionUG63_18_18_6_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_projectionUG63_18_18_6_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80]
private theorem cMF_projectionUG63_18_18_6_4 : cFastB 18 18 6 81 18 18 = 91 := by decide +kernel
private theorem root_projectionUG63_18_18_6_4 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem cm_projectionUG63_18_18_6_4 : buildCMid 18 18 6 81 (nmin (63 + 1) 18) 0 = cML_projectionUG63_18_18_6_4 := by decide +kernel
private theorem rl_projectionUG63_18_18_6_4 : buildRInf 4 91 200 1 = rIL_projectionUG63_18_18_6_4 := by decide +kernel
private theorem projectionUG63_18_18_6_4_0 : pluckerChunk 63 18 18 6 81 4 9 cML_projectionUG63_18_18_6_4 rIL_projectionUG63_18_18_6_4 91 26 73 0 0 = (63615, 526611) := by decide +kernel
private theorem projectionUG63_18_18_6_4_1 : pluckerChunk 63 18 18 6 81 4 9 cML_projectionUG63_18_18_6_4 rIL_projectionUG63_18_18_6_4 91 26 47 63615 526611 = (129980, 2190845) := by decide +kernel
private theorem projectionUG63_18_18_6_4_2 : pluckerChunk 63 18 18 6 81 4 9 cML_projectionUG63_18_18_6_4 rIL_projectionUG63_18_18_6_4 91 26 21 129980 2190845 = (140745, 2684527) := by decide +kernel
private theorem projectionUG63_18_18_6_4_3 : pluckerChunk 63 18 18 6 81 4 9 cML_projectionUG63_18_18_6_4 rIL_projectionUG63_18_18_6_4 91 21 0 140745 2684527 = (140745, 2684527) := by decide +kernel
theorem projectionUG63_18_18_6_4 : pluckerUGFast 63 18 18 6 81 4 = (140745, 2684527) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG63_18_18_6_4 root_projectionUG63_18_18_6_4 cm_projectionUG63_18_18_6_4 rl_projectionUG63_18_18_6_4
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_18_18_6_4_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_18_18_6_4_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_18_18_6_4_2]
  exact projectionUG63_18_18_6_4_3
private def cML_projectionUG63_18_18_6_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_projectionUG63_18_18_6_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81]
private theorem cMF_projectionUG63_18_18_6_6 : cFastB 18 18 6 81 18 18 = 91 := by decide +kernel
private theorem root_projectionUG63_18_18_6_6 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem cm_projectionUG63_18_18_6_6 : buildCMid 18 18 6 81 (nmin (63 + 1) 18) 0 = cML_projectionUG63_18_18_6_6 := by decide +kernel
private theorem rl_projectionUG63_18_18_6_6 : buildRInf 6 91 200 1 = rIL_projectionUG63_18_18_6_6 := by decide +kernel
private theorem projectionUG63_18_18_6_6_0 : pluckerChunk 63 18 18 6 81 6 9 cML_projectionUG63_18_18_6_6 rIL_projectionUG63_18_18_6_6 91 26 73 0 0 = (60722, 633210) := by decide +kernel
private theorem projectionUG63_18_18_6_6_1 : pluckerChunk 63 18 18 6 81 6 9 cML_projectionUG63_18_18_6_6 rIL_projectionUG63_18_18_6_6 91 26 47 60722 633210 = (121133, 2292036) := by decide +kernel
private theorem projectionUG63_18_18_6_6_2 : pluckerChunk 63 18 18 6 81 6 9 cML_projectionUG63_18_18_6_6 rIL_projectionUG63_18_18_6_6 91 26 21 121133 2292036 = (128633, 2650229) := by decide +kernel
private theorem projectionUG63_18_18_6_6_3 : pluckerChunk 63 18 18 6 81 6 9 cML_projectionUG63_18_18_6_6 rIL_projectionUG63_18_18_6_6 91 21 0 128633 2650229 = (128633, 2650229) := by decide +kernel
theorem projectionUG63_18_18_6_6 : pluckerUGFast 63 18 18 6 81 6 = (128633, 2650229) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG63_18_18_6_6 root_projectionUG63_18_18_6_6 cm_projectionUG63_18_18_6_6 rl_projectionUG63_18_18_6_6
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_18_18_6_6_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_18_18_6_6_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, projectionUG63_18_18_6_6_2]
  exact projectionUG63_18_18_6_6_3
theorem projectionStats64_20_20_8 : triStatsFast 64 20 20 8 = (6435, 236886, 81072) := by decide +kernel

private theorem projectionRank47_64_20_20_8_0 : triRankChunk 47 20 20 8 65 0 0 = 89312 := by decide +kernel
theorem projectionRank47_64_20_20_8 : triRankFastB 47 64 20 20 8 = 89312 := by
  apply triRankFastB_of_chunk
  exact projectionRank47_64_20_20_8_0
private def cML_projectionUG64_20_20_8_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_projectionUG64_20_20_8_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem cMF_projectionUG64_20_20_8_0 : cFastB 20 20 8 84 20 20 = 117 := by decide +kernel
private theorem root_projectionUG64_20_20_8_0 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_projectionUG64_20_20_8_0 : buildCMid 20 20 8 84 (nmin (64 + 1) 20) 0 = cML_projectionUG64_20_20_8_0 := by decide +kernel
private theorem rl_projectionUG64_20_20_8_0 : buildRInf 0 117 200 1 = rIL_projectionUG64_20_20_8_0 := by decide +kernel
private theorem projectionUG64_20_20_8_0_0 : pluckerChunk 64 20 20 8 84 0 10 cML_projectionUG64_20_20_8_0 rIL_projectionUG64_20_20_8_0 117 26 78 0 0 = (81373, 260469) := by decide +kernel
private theorem projectionUG64_20_20_8_0_1 : pluckerChunk 64 20 20 8 84 0 10 cML_projectionUG64_20_20_8_0 rIL_projectionUG64_20_20_8_0 117 26 52 81373 260469 = (197336, 2061024) := by decide +kernel
private theorem projectionUG64_20_20_8_0_2 : pluckerChunk 64 20 20 8 84 0 10 cML_projectionUG64_20_20_8_0 rIL_projectionUG64_20_20_8_0 117 26 26 197336 2061024 = (236241, 3548919) := by decide +kernel
private theorem projectionUG64_20_20_8_0_3 : pluckerChunk 64 20 20 8 84 0 10 cML_projectionUG64_20_20_8_0 rIL_projectionUG64_20_20_8_0 117 26 0 236241 3548919 = (236727, 3576883) := by decide +kernel
theorem projectionUG64_20_20_8_0 : pluckerUGFast 64 20 20 8 84 0 = (236727, 3576883) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG64_20_20_8_0 root_projectionUG64_20_20_8_0 cm_projectionUG64_20_20_8_0 rl_projectionUG64_20_20_8_0
  rw [show 20 + 84 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, projectionUG64_20_20_8_0_0]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, projectionUG64_20_20_8_0_1]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, projectionUG64_20_20_8_0_2]
  exact projectionUG64_20_20_8_0_3
private def cML_projectionUG64_20_20_8_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_projectionUG64_20_20_8_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_projectionUG64_20_20_8_1 : cFastB 20 20 8 84 20 20 = 117 := by decide +kernel
private theorem root_projectionUG64_20_20_8_1 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_projectionUG64_20_20_8_1 : buildCMid 20 20 8 84 (nmin (64 + 1) 20) 0 = cML_projectionUG64_20_20_8_1 := by decide +kernel
private theorem rl_projectionUG64_20_20_8_1 : buildRInf 1 117 200 1 = rIL_projectionUG64_20_20_8_1 := by decide +kernel
private theorem projectionUG64_20_20_8_1_0 : pluckerChunk 64 20 20 8 84 1 10 cML_projectionUG64_20_20_8_1 rIL_projectionUG64_20_20_8_1 117 26 78 0 0 = (79647, 344044) := by decide +kernel
private theorem projectionUG64_20_20_8_1_1 : pluckerChunk 64 20 20 8 84 1 10 cML_projectionUG64_20_20_8_1 rIL_projectionUG64_20_20_8_1 117 26 52 79647 344044 = (188489, 2272131) := by decide +kernel
private theorem projectionUG64_20_20_8_1_2 : pluckerChunk 64 20 20 8 84 1 10 cML_projectionUG64_20_20_8_1 rIL_projectionUG64_20_20_8_1 117 26 26 188489 2272131 = (220513, 3558662) := by decide +kernel
private theorem projectionUG64_20_20_8_1_3 : pluckerChunk 64 20 20 8 84 1 10 cML_projectionUG64_20_20_8_1 rIL_projectionUG64_20_20_8_1 117 26 0 220513 3558662 = (220613, 3564678) := by decide +kernel
theorem projectionUG64_20_20_8_1 : pluckerUGFast 64 20 20 8 84 1 = (220613, 3564678) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG64_20_20_8_1 root_projectionUG64_20_20_8_1 cm_projectionUG64_20_20_8_1 rl_projectionUG64_20_20_8_1
  rw [show 20 + 84 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, projectionUG64_20_20_8_1_0]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, projectionUG64_20_20_8_1_1]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, projectionUG64_20_20_8_1_2]
  exact projectionUG64_20_20_8_1_3

end Koala7000.MiddleBanks
