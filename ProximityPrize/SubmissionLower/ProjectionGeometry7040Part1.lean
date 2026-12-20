import ProximityPrize.SubmissionLower.FractionalDimensions7040W9
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats38_11_11_4 : triStatsFast 38 11 11 4 = (1340, 29000, 9090) := by decide +kernel

private theorem projectionRank28_38_11_11_4_0 : triRankChunk 28 11 11 4 39 0 0 = 11410 := by decide +kernel
theorem projectionRank28_38_11_11_4 : triRankFastB 28 38 11 11 4 = 11410 := by
  apply triRankFastB_of_chunk
  exact projectionRank28_38_11_11_4_0
private def cML_projectionUG38_11_11_4_0 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_projectionUG38_11_11_4_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_projectionUG38_11_11_4_0 : cFastB 11 11 4 49 11 11 = 40 := by decide +kernel
private theorem root_projectionUG38_11_11_4_0 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_projectionUG38_11_11_4_0 : buildCMid 11 11 4 49 (nmin (38 + 1) 11) 0 = cML_projectionUG38_11_11_4_0 := by decide +kernel
private theorem rl_projectionUG38_11_11_4_0 : buildRInf 0 40 200 1 = rIL_projectionUG38_11_11_4_0 := by decide +kernel
private theorem projectionUG38_11_11_4_0_0 : pluckerChunk 38 11 11 4 49 0 6 cML_projectionUG38_11_11_4_0 rIL_projectionUG38_11_11_4_0 40 26 34 0 0 = (21211, 113725) := by decide +kernel
private theorem projectionUG38_11_11_4_0_1 : pluckerChunk 38 11 11 4 49 0 6 cML_projectionUG38_11_11_4_0 rIL_projectionUG38_11_11_4_0 40 26 8 21211 113725 = (28968, 274452) := by decide +kernel
private theorem projectionUG38_11_11_4_0_2 : pluckerChunk 38 11 11 4 49 0 6 cML_projectionUG38_11_11_4_0 rIL_projectionUG38_11_11_4_0 40 8 0 28968 274452 = (28968, 274452) := by decide +kernel
theorem projectionUG38_11_11_4_0 : pluckerUGFast 38 11 11 4 49 0 = (28968, 274452) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG38_11_11_4_0 root_projectionUG38_11_11_4_0 cm_projectionUG38_11_11_4_0 rl_projectionUG38_11_11_4_0
  rw [show 11 + 49 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, projectionUG38_11_11_4_0_0]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, projectionUG38_11_11_4_0_1]
  exact projectionUG38_11_11_4_0_2
theorem projectionStats42_12_12_4 : triStatsFast 42 12 12 4 = (1665, 39765, 12190) := by decide +kernel

private theorem projectionRank31_42_12_12_4_0 : triRankChunk 31 12 12 4 43 0 0 = 15730 := by decide +kernel
theorem projectionRank31_42_12_12_4 : triRankFastB 31 42 12 12 4 = 15730 := by
  apply triRankFastB_of_chunk
  exact projectionRank31_42_12_12_4_0
private def cML_projectionUG42_12_12_4_0 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_projectionUG42_12_12_4_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_projectionUG42_12_12_4_0 : cFastB 12 12 4 54 12 12 = 45 := by decide +kernel
private theorem root_projectionUG42_12_12_4_0 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_projectionUG42_12_12_4_0 : buildCMid 12 12 4 54 (nmin (42 + 1) 12) 0 = cML_projectionUG42_12_12_4_0 := by decide +kernel
private theorem rl_projectionUG42_12_12_4_0 : buildRInf 0 45 200 1 = rIL_projectionUG42_12_12_4_0 := by decide +kernel
private theorem projectionUG42_12_12_4_0_0 : pluckerChunk 42 12 12 4 54 0 6 cML_projectionUG42_12_12_4_0 rIL_projectionUG42_12_12_4_0 45 26 40 0 0 = (26493, 135438) := by decide +kernel
private theorem projectionUG42_12_12_4_0_1 : pluckerChunk 42 12 12 4 54 0 6 cML_projectionUG42_12_12_4_0 rIL_projectionUG42_12_12_4_0 45 26 14 26493 135438 = (39645, 414183) := by decide +kernel
private theorem projectionUG42_12_12_4_0_2 : pluckerChunk 42 12 12 4 54 0 6 cML_projectionUG42_12_12_4_0 rIL_projectionUG42_12_12_4_0 45 14 0 39645 414183 = (39660, 414787) := by decide +kernel
theorem projectionUG42_12_12_4_0 : pluckerUGFast 42 12 12 4 54 0 = (39660, 414787) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG42_12_12_4_0 root_projectionUG42_12_12_4_0 cm_projectionUG42_12_12_4_0 rl_projectionUG42_12_12_4_0
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, projectionUG42_12_12_4_0_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, projectionUG42_12_12_4_0_1]
  exact projectionUG42_12_12_4_0_2
theorem projectionStats42_12_12_5 : triStatsFast 42 12 12 5 = (1776, 42428, 13409) := by decide +kernel

private theorem projectionRank31_42_12_12_5_0 : triRankChunk 31 12 12 5 43 0 0 = 16755 := by decide +kernel
theorem projectionRank31_42_12_12_5 : triRankFastB 31 42 12 12 5 = 16755 := by
  apply triRankFastB_of_chunk
  exact projectionRank31_42_12_12_5_0
private def cML_projectionUG42_12_12_5_0 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_projectionUG42_12_12_5_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_projectionUG42_12_12_5_0 : cFastB 12 12 5 54 12 12 = 48 := by decide +kernel
private theorem root_projectionUG42_12_12_5_0 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_projectionUG42_12_12_5_0 : buildCMid 12 12 5 54 (nmin (42 + 1) 12) 0 = cML_projectionUG42_12_12_5_0 := by decide +kernel
private theorem rl_projectionUG42_12_12_5_0 : buildRInf 0 48 200 1 = rIL_projectionUG42_12_12_5_0 := by decide +kernel
private theorem projectionUG42_12_12_5_0_0 : pluckerChunk 42 12 12 5 54 0 6 cML_projectionUG42_12_12_5_0 rIL_projectionUG42_12_12_5_0 48 26 40 0 0 = (28043, 139483) := by decide +kernel
private theorem projectionUG42_12_12_5_0_1 : pluckerChunk 42 12 12 5 54 0 6 cML_projectionUG42_12_12_5_0 rIL_projectionUG42_12_12_5_0 48 26 14 28043 139483 = (42404, 440623) := by decide +kernel
private theorem projectionUG42_12_12_5_0_2 : pluckerChunk 42 12 12 5 54 0 6 cML_projectionUG42_12_12_5_0 rIL_projectionUG42_12_12_5_0 48 14 0 42404 440623 = (42428, 441579) := by decide +kernel
theorem projectionUG42_12_12_5_0 : pluckerUGFast 42 12 12 5 54 0 = (42428, 441579) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG42_12_12_5_0 root_projectionUG42_12_12_5_0 cm_projectionUG42_12_12_5_0 rl_projectionUG42_12_12_5_0
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, projectionUG42_12_12_5_0_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, projectionUG42_12_12_5_0_1]
  exact projectionUG42_12_12_5_0_2
private def cML_projectionUG42_12_12_5_1 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_projectionUG42_12_12_5_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46]
private theorem cMF_projectionUG42_12_12_5_1 : cFastB 12 12 5 54 12 12 = 48 := by decide +kernel
private theorem root_projectionUG42_12_12_5_1 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_projectionUG42_12_12_5_1 : buildCMid 12 12 5 54 (nmin (42 + 1) 12) 0 = cML_projectionUG42_12_12_5_1 := by decide +kernel
private theorem rl_projectionUG42_12_12_5_1 : buildRInf 1 48 200 1 = rIL_projectionUG42_12_12_5_1 := by decide +kernel
private theorem projectionUG42_12_12_5_1_0 : pluckerChunk 42 12 12 5 54 1 6 cML_projectionUG42_12_12_5_1 rIL_projectionUG42_12_12_5_1 48 26 40 0 0 = (26599, 172373) := by decide +kernel
private theorem projectionUG42_12_12_5_1_1 : pluckerChunk 42 12 12 5 54 1 6 cML_projectionUG42_12_12_5_1 rIL_projectionUG42_12_12_5_1 48 26 14 26599 172373 = (38416, 438945) := by decide +kernel
private theorem projectionUG42_12_12_5_1_2 : pluckerChunk 42 12 12 5 54 1 6 cML_projectionUG42_12_12_5_1 rIL_projectionUG42_12_12_5_1 48 14 0 38416 438945 = (38416, 438945) := by decide +kernel
theorem projectionUG42_12_12_5_1 : pluckerUGFast 42 12 12 5 54 1 = (38416, 438945) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG42_12_12_5_1 root_projectionUG42_12_12_5_1 cm_projectionUG42_12_12_5_1 rl_projectionUG42_12_12_5_1
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, projectionUG42_12_12_5_1_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, projectionUG42_12_12_5_1_1]
  exact projectionUG42_12_12_5_1_2
theorem projectionStats44_12_12_5 : triStatsFast 44 12 12 5 = (1872, 46604, 14155) := by decide +kernel

private theorem projectionRank32_44_12_12_5_0 : triRankChunk 32 12 12 5 45 0 0 = 18003 := by decide +kernel
theorem projectionRank32_44_12_12_5 : triRankFastB 32 44 12 12 5 = 18003 := by
  apply triRankFastB_of_chunk
  exact projectionRank32_44_12_12_5_0
private def cML_projectionUG44_12_12_5_0 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_projectionUG44_12_12_5_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_projectionUG44_12_12_5_0 : cFastB 12 12 5 56 12 12 = 48 := by decide +kernel
private theorem root_projectionUG44_12_12_5_0 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_projectionUG44_12_12_5_0 : buildCMid 12 12 5 56 (nmin (44 + 1) 12) 0 = cML_projectionUG44_12_12_5_0 := by decide +kernel
private theorem rl_projectionUG44_12_12_5_0 : buildRInf 0 48 200 1 = rIL_projectionUG44_12_12_5_0 := by decide +kernel
private theorem projectionUG44_12_12_5_0_0 : pluckerChunk 44 12 12 5 56 0 6 cML_projectionUG44_12_12_5_0 rIL_projectionUG44_12_12_5_0 48 26 42 0 0 = (29793, 148931) := by decide +kernel
private theorem projectionUG44_12_12_5_0_1 : pluckerChunk 44 12 12 5 56 0 6 cML_projectionUG44_12_12_5_0 rIL_projectionUG44_12_12_5_0 48 26 16 29793 148931 = (46485, 508195) := by decide +kernel
private theorem projectionUG44_12_12_5_0_2 : pluckerChunk 44 12 12 5 56 0 6 cML_projectionUG44_12_12_5_0 rIL_projectionUG44_12_12_5_0 48 16 0 46485 508195 = (46604, 512957) := by decide +kernel
theorem projectionUG44_12_12_5_0 : pluckerUGFast 44 12 12 5 56 0 = (46604, 512957) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG44_12_12_5_0 root_projectionUG44_12_12_5_0 cm_projectionUG44_12_12_5_0 rl_projectionUG44_12_12_5_0
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG44_12_12_5_0_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG44_12_12_5_0_1]
  exact projectionUG44_12_12_5_0_2
private def cML_projectionUG44_12_12_5_1 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_projectionUG44_12_12_5_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46]
private theorem cMF_projectionUG44_12_12_5_1 : cFastB 12 12 5 56 12 12 = 48 := by decide +kernel
private theorem root_projectionUG44_12_12_5_1 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_projectionUG44_12_12_5_1 : buildCMid 12 12 5 56 (nmin (44 + 1) 12) 0 = cML_projectionUG44_12_12_5_1 := by decide +kernel
private theorem rl_projectionUG44_12_12_5_1 : buildRInf 1 48 200 1 = rIL_projectionUG44_12_12_5_1 := by decide +kernel
private theorem projectionUG44_12_12_5_1_0 : pluckerChunk 44 12 12 5 56 1 6 cML_projectionUG44_12_12_5_1 rIL_projectionUG44_12_12_5_1 48 26 42 0 0 = (28349, 184709) := by decide +kernel
private theorem projectionUG44_12_12_5_1_1 : pluckerChunk 44 12 12 5 56 1 6 cML_projectionUG44_12_12_5_1 rIL_projectionUG44_12_12_5_1 48 26 16 28349 184709 = (42361, 509634) := by decide +kernel
private theorem projectionUG44_12_12_5_1_2 : pluckerChunk 44 12 12 5 56 1 6 cML_projectionUG44_12_12_5_1 rIL_projectionUG44_12_12_5_1 48 16 0 42361 509634 = (42374, 510185) := by decide +kernel
theorem projectionUG44_12_12_5_1 : pluckerUGFast 44 12 12 5 56 1 = (42374, 510185) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG44_12_12_5_1 root_projectionUG44_12_12_5_1 cm_projectionUG44_12_12_5_1 rl_projectionUG44_12_12_5_1
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG44_12_12_5_1_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG44_12_12_5_1_1]
  exact projectionUG44_12_12_5_1_2

end Koala7000.MiddleBanks
