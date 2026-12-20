import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part11
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats76_23_23_9 : triStatsFast 76 23 23 9 = (9825, 427825, 142355) := by decide +kernel

private theorem projectionRank56_76_23_23_9_0 : triRankChunk 56 23 23 9 70 7 0 = 159270 := by decide +kernel
private theorem projectionRank56_76_23_23_9_1 : triRankChunk 56 23 23 9 7 0 159270 = 163596 := by decide +kernel
theorem projectionRank56_76_23_23_9 : triRankFastB 56 76 23 23 9 = 163596 := by
  apply triRankFastB_of_chunk
  rw [show 76 + 1 = 70 + 7 by decide, triRankChunk_add, Nat.zero_add, projectionRank56_76_23_23_9_0]
  exact projectionRank56_76_23_23_9_1
private def cML_projectionUG76_23_23_9_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_projectionUG76_23_23_9_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144]
private theorem cMF_projectionUG76_23_23_9_0 : cFastB 23 23 9 99 23 23 = 150 := by decide +kernel
private theorem root_projectionUG76_23_23_9_0 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_projectionUG76_23_23_9_0 : buildCMid 23 23 9 99 (nmin (76 + 1) 23) 0 = cML_projectionUG76_23_23_9_0 := by decide +kernel
private theorem rl_projectionUG76_23_23_9_0 : buildRInf 0 150 200 1 = rIL_projectionUG76_23_23_9_0 := by decide +kernel
private theorem projectionUG76_23_23_9_0_0 : pluckerChunk 76 23 23 9 99 0 12 cML_projectionUG76_23_23_9_0 rIL_projectionUG76_23_23_9_0 150 26 96 0 0 = (108230, 320024) := by decide +kernel
private theorem projectionUG76_23_23_9_0_1 : pluckerChunk 76 23 23 9 99 0 12 cML_projectionUG76_23_23_9_0 rIL_projectionUG76_23_23_9_0 150 26 70 108230 320024 = (308757, 2981178) := by decide +kernel
private theorem projectionUG76_23_23_9_0_2 : pluckerChunk 76 23 23 9 99 0 12 cML_projectionUG76_23_23_9_0 rIL_projectionUG76_23_23_9_0 150 26 44 308757 2981178 = (411536, 6772381) := by decide +kernel
private theorem projectionUG76_23_23_9_0_3 : pluckerChunk 76 23 23 9 99 0 12 cML_projectionUG76_23_23_9_0 rIL_projectionUG76_23_23_9_0 150 26 18 411536 6772381 = (427387, 7685005) := by decide +kernel
private theorem projectionUG76_23_23_9_0_4 : pluckerChunk 76 23 23 9 99 0 12 cML_projectionUG76_23_23_9_0 rIL_projectionUG76_23_23_9_0 150 18 0 427387 7685005 = (427387, 7685005) := by decide +kernel
theorem projectionUG76_23_23_9_0 : pluckerUGFast 76 23 23 9 99 0 = (427387, 7685005) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG76_23_23_9_0 root_projectionUG76_23_23_9_0 cm_projectionUG76_23_23_9_0 rl_projectionUG76_23_23_9_0
  rw [show 23 + 99 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_0_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_0_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_0_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_0_3]
  exact projectionUG76_23_23_9_0_4
private def cML_projectionUG76_23_23_9_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_projectionUG76_23_23_9_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem cMF_projectionUG76_23_23_9_1 : cFastB 23 23 9 99 23 23 = 150 := by decide +kernel
private theorem root_projectionUG76_23_23_9_1 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_projectionUG76_23_23_9_1 : buildCMid 23 23 9 99 (nmin (76 + 1) 23) 0 = cML_projectionUG76_23_23_9_1 := by decide +kernel
private theorem rl_projectionUG76_23_23_9_1 : buildRInf 1 150 200 1 = rIL_projectionUG76_23_23_9_1 := by decide +kernel
private theorem projectionUG76_23_23_9_1_0 : pluckerChunk 76 23 23 9 99 1 12 cML_projectionUG76_23_23_9_1 rIL_projectionUG76_23_23_9_1 150 26 96 0 0 = (106501, 425304) := by decide +kernel
private theorem projectionUG76_23_23_9_1_1 : pluckerChunk 76 23 23 9 99 1 12 cML_projectionUG76_23_23_9_1 rIL_projectionUG76_23_23_9_1 150 26 70 106501 425304 = (298494, 3368424) := by decide +kernel
private theorem projectionUG76_23_23_9_1_2 : pluckerChunk 76 23 23 9 99 1 12 cML_projectionUG76_23_23_9_1 rIL_projectionUG76_23_23_9_1 150 26 44 298494 3368424 = (391293, 7011988) := by decide +kernel
private theorem projectionUG76_23_23_9_1_3 : pluckerChunk 76 23 23 9 99 1 12 cML_projectionUG76_23_23_9_1 rIL_projectionUG76_23_23_9_1 150 26 18 391293 7011988 = (402300, 7667098) := by decide +kernel
private theorem projectionUG76_23_23_9_1_4 : pluckerChunk 76 23 23 9 99 1 12 cML_projectionUG76_23_23_9_1 rIL_projectionUG76_23_23_9_1 150 18 0 402300 7667098 = (402300, 7667098) := by decide +kernel
theorem projectionUG76_23_23_9_1 : pluckerUGFast 76 23 23 9 99 1 = (402300, 7667098) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG76_23_23_9_1 root_projectionUG76_23_23_9_1 cm_projectionUG76_23_23_9_1 rl_projectionUG76_23_23_9_1
  rw [show 23 + 99 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_1_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_1_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_1_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_1_3]
  exact projectionUG76_23_23_9_1_4
private def cML_projectionUG76_23_23_9_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_projectionUG76_23_23_9_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147]
private theorem cMF_projectionUG76_23_23_9_2 : cFastB 23 23 9 99 23 23 = 150 := by decide +kernel
private theorem root_projectionUG76_23_23_9_2 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_projectionUG76_23_23_9_2 : buildCMid 23 23 9 99 (nmin (76 + 1) 23) 0 = cML_projectionUG76_23_23_9_2 := by decide +kernel
private theorem rl_projectionUG76_23_23_9_2 : buildRInf 2 150 200 1 = rIL_projectionUG76_23_23_9_2 := by decide +kernel
private theorem projectionUG76_23_23_9_2_0 : pluckerChunk 76 23 23 9 99 2 12 cML_projectionUG76_23_23_9_2 rIL_projectionUG76_23_23_9_2 150 26 96 0 0 = (104775, 526870) := by decide +kernel
private theorem projectionUG76_23_23_9_2_1 : pluckerChunk 76 23 23 9 99 2 12 cML_projectionUG76_23_23_9_2 rIL_projectionUG76_23_23_9_2 150 26 70 104775 526870 = (289091, 3697955) := by decide +kernel
private theorem projectionUG76_23_23_9_2_2 : pluckerChunk 76 23 23 9 99 2 12 cML_projectionUG76_23_23_9_2 rIL_projectionUG76_23_23_9_2 150 26 44 289091 3697955 = (373321, 7176322) := by decide +kernel
private theorem projectionUG76_23_23_9_2_3 : pluckerChunk 76 23 23 9 99 2 12 cML_projectionUG76_23_23_9_2 rIL_projectionUG76_23_23_9_2 150 26 18 373321 7176322 = (380853, 7637875) := by decide +kernel
private theorem projectionUG76_23_23_9_2_4 : pluckerChunk 76 23 23 9 99 2 12 cML_projectionUG76_23_23_9_2 rIL_projectionUG76_23_23_9_2 150 18 0 380853 7637875 = (380853, 7637875) := by decide +kernel
theorem projectionUG76_23_23_9_2 : pluckerUGFast 76 23 23 9 99 2 = (380853, 7637875) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG76_23_23_9_2 root_projectionUG76_23_23_9_2 cm_projectionUG76_23_23_9_2 rl_projectionUG76_23_23_9_2
  rw [show 23 + 99 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_2_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_2_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_2_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_2_3]
  exact projectionUG76_23_23_9_2_4
private def cML_projectionUG76_23_23_9_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_projectionUG76_23_23_9_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139]
private theorem cMF_projectionUG76_23_23_9_4 : cFastB 23 23 9 99 23 23 = 150 := by decide +kernel
private theorem root_projectionUG76_23_23_9_4 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_projectionUG76_23_23_9_4 : buildCMid 23 23 9 99 (nmin (76 + 1) 23) 0 = cML_projectionUG76_23_23_9_4 := by decide +kernel
private theorem rl_projectionUG76_23_23_9_4 : buildRInf 4 150 200 1 = rIL_projectionUG76_23_23_9_4 := by decide +kernel
private theorem projectionUG76_23_23_9_4_0 : pluckerChunk 76 23 23 9 99 4 12 cML_projectionUG76_23_23_9_4 rIL_projectionUG76_23_23_9_4 150 26 96 0 0 = (101365, 717074) := by decide +kernel
private theorem projectionUG76_23_23_9_4_1 : pluckerChunk 76 23 23 9 99 4 12 cML_projectionUG76_23_23_9_4 rIL_projectionUG76_23_23_9_4 150 26 70 101365 717074 = (272536, 4218951) := by decide +kernel
private theorem projectionUG76_23_23_9_4_2 : pluckerChunk 76 23 23 9 99 4 12 cML_projectionUG76_23_23_9_4 rIL_projectionUG76_23_23_9_4 150 26 44 272536 4218951 = (342765, 7350023) := by decide +kernel
private theorem projectionUG76_23_23_9_4_3 : pluckerChunk 76 23 23 9 99 4 12 cML_projectionUG76_23_23_9_4 rIL_projectionUG76_23_23_9_4 150 26 18 342765 7350023 = (346056, 7562152) := by decide +kernel
private theorem projectionUG76_23_23_9_4_4 : pluckerChunk 76 23 23 9 99 4 12 cML_projectionUG76_23_23_9_4 rIL_projectionUG76_23_23_9_4 150 18 0 346056 7562152 = (346056, 7562152) := by decide +kernel
theorem projectionUG76_23_23_9_4 : pluckerUGFast 76 23 23 9 99 4 = (346056, 7562152) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG76_23_23_9_4 root_projectionUG76_23_23_9_4 cm_projectionUG76_23_23_9_4 rl_projectionUG76_23_23_9_4
  rw [show 23 + 99 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_4_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_4_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_4_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_4_3]
  exact projectionUG76_23_23_9_4_4
private def cML_projectionUG76_23_23_9_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_projectionUG76_23_23_9_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147]
private theorem cMF_projectionUG76_23_23_9_6 : cFastB 23 23 9 99 23 23 = 150 := by decide +kernel
private theorem root_projectionUG76_23_23_9_6 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_projectionUG76_23_23_9_6 : buildCMid 23 23 9 99 (nmin (76 + 1) 23) 0 = cML_projectionUG76_23_23_9_6 := by decide +kernel
private theorem rl_projectionUG76_23_23_9_6 : buildRInf 6 150 200 1 = rIL_projectionUG76_23_23_9_6 := by decide +kernel
private theorem projectionUG76_23_23_9_6_0 : pluckerChunk 76 23 23 9 99 6 12 cML_projectionUG76_23_23_9_6 rIL_projectionUG76_23_23_9_6 150 26 96 0 0 = (97980, 892137) := by decide +kernel
private theorem projectionUG76_23_23_9_6_1 : pluckerChunk 76 23 23 9 99 6 12 cML_projectionUG76_23_23_9_6 rIL_projectionUG76_23_23_9_6 150 26 70 97980 892137 = (258214, 4608637) := by decide +kernel
private theorem projectionUG76_23_23_9_6_2 : pluckerChunk 76 23 23 9 99 6 12 cML_projectionUG76_23_23_9_6 rIL_projectionUG76_23_23_9_6 150 26 44 258214 4608637 = (317386, 7395067) := by decide +kernel
private theorem projectionUG76_23_23_9_6_3 : pluckerChunk 76 23 23 9 99 6 12 cML_projectionUG76_23_23_9_6 rIL_projectionUG76_23_23_9_6 150 26 18 317386 7395067 = (318624, 7478421) := by decide +kernel
private theorem projectionUG76_23_23_9_6_4 : pluckerChunk 76 23 23 9 99 6 12 cML_projectionUG76_23_23_9_6 rIL_projectionUG76_23_23_9_6 150 18 0 318624 7478421 = (318624, 7478421) := by decide +kernel
theorem projectionUG76_23_23_9_6 : pluckerUGFast 76 23 23 9 99 6 = (318624, 7478421) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG76_23_23_9_6 root_projectionUG76_23_23_9_6 cm_projectionUG76_23_23_9_6 rl_projectionUG76_23_23_9_6
  rw [show 23 + 99 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_6_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_6_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_6_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_6_3]
  exact projectionUG76_23_23_9_6_4
private def cML_projectionUG76_23_23_9_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_projectionUG76_23_23_9_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141]
private theorem cMF_projectionUG76_23_23_9_7 : cFastB 23 23 9 99 23 23 = 150 := by decide +kernel
private theorem root_projectionUG76_23_23_9_7 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_projectionUG76_23_23_9_7 : buildCMid 23 23 9 99 (nmin (76 + 1) 23) 0 = cML_projectionUG76_23_23_9_7 := by decide +kernel
private theorem rl_projectionUG76_23_23_9_7 : buildRInf 7 150 200 1 = rIL_projectionUG76_23_23_9_7 := by decide +kernel
private theorem projectionUG76_23_23_9_7_0 : pluckerChunk 76 23 23 9 99 7 12 cML_projectionUG76_23_23_9_7 rIL_projectionUG76_23_23_9_7 150 26 96 0 0 = (96292, 974334) := by decide +kernel
private theorem projectionUG76_23_23_9_7_1 : pluckerChunk 76 23 23 9 99 7 12 cML_projectionUG76_23_23_9_7 rIL_projectionUG76_23_23_9_7 150 26 70 96292 974334 = (251663, 4767386) := by decide +kernel
private theorem projectionUG76_23_23_9_7_2 : pluckerChunk 76 23 23 9 99 7 12 cML_projectionUG76_23_23_9_7 rIL_projectionUG76_23_23_9_7 150 26 44 251663 4767386 = (306075, 7386583) := by decide +kernel
private theorem projectionUG76_23_23_9_7_3 : pluckerChunk 76 23 23 9 99 7 12 cML_projectionUG76_23_23_9_7 rIL_projectionUG76_23_23_9_7 150 26 18 306075 7386583 = (306765, 7433993) := by decide +kernel
private theorem projectionUG76_23_23_9_7_4 : pluckerChunk 76 23 23 9 99 7 12 cML_projectionUG76_23_23_9_7 rIL_projectionUG76_23_23_9_7 150 18 0 306765 7433993 = (306765, 7433993) := by decide +kernel
theorem projectionUG76_23_23_9_7 : pluckerUGFast 76 23 23 9 99 7 = (306765, 7433993) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG76_23_23_9_7 root_projectionUG76_23_23_9_7 cm_projectionUG76_23_23_9_7 rl_projectionUG76_23_23_9_7
  rw [show 23 + 99 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_7_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_7_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_7_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG76_23_23_9_7_3]
  exact projectionUG76_23_23_9_7_4
theorem projectionStats77_22_22_9 : triStatsFast 77 22 22 9 = (9380, 411005, 130905) := by decide +kernel

private theorem projectionRank56_77_22_22_9_0 : triRankChunk 56 22 22 9 70 8 0 = 148870 := by decide +kernel
private theorem projectionRank56_77_22_22_9_1 : triRankChunk 56 22 22 9 8 0 148870 = 154960 := by decide +kernel
theorem projectionRank56_77_22_22_9 : triRankFastB 56 77 22 22 9 = 154960 := by
  apply triRankFastB_of_chunk
  rw [show 77 + 1 = 70 + 8 by decide, triRankChunk_add, Nat.zero_add, projectionRank56_77_22_22_9_0]
  exact projectionRank56_77_22_22_9_1
private def cML_projectionUG77_22_22_9_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_projectionUG77_22_22_9_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132]
private theorem cMF_projectionUG77_22_22_9_0 : cFastB 22 22 9 99 22 22 = 140 := by decide +kernel
private theorem root_projectionUG77_22_22_9_0 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_projectionUG77_22_22_9_0 : buildCMid 22 22 9 99 (nmin (77 + 1) 22) 0 = cML_projectionUG77_22_22_9_0 := by decide +kernel
private theorem rl_projectionUG77_22_22_9_0 : buildRInf 0 140 200 1 = rIL_projectionUG77_22_22_9_0 := by decide +kernel
private theorem projectionUG77_22_22_9_0_0 : pluckerChunk 77 22 22 9 99 0 11 cML_projectionUG77_22_22_9_0 rIL_projectionUG77_22_22_9_0 140 26 95 0 0 = (108110, 324654) := by decide +kernel
private theorem projectionUG77_22_22_9_0_1 : pluckerChunk 77 22 22 9 99 0 11 cML_projectionUG77_22_22_9_0 rIL_projectionUG77_22_22_9_0 140 26 69 108110 324654 = (297770, 2983751) := by decide +kernel
private theorem projectionUG77_22_22_9_0_2 : pluckerChunk 77 22 22 9 99 0 11 cML_projectionUG77_22_22_9_0 rIL_projectionUG77_22_22_9_0 140 26 43 297770 2983751 = (395322, 6688257) := by decide +kernel
private theorem projectionUG77_22_22_9_0_3 : pluckerChunk 77 22 22 9 99 0 11 cML_projectionUG77_22_22_9_0 rIL_projectionUG77_22_22_9_0 140 26 17 395322 6688257 = (410810, 7596788) := by decide +kernel
private theorem projectionUG77_22_22_9_0_4 : pluckerChunk 77 22 22 9 99 0 11 cML_projectionUG77_22_22_9_0 rIL_projectionUG77_22_22_9_0 140 17 0 410810 7596788 = (410810, 7596788) := by decide +kernel
theorem projectionUG77_22_22_9_0 : pluckerUGFast 77 22 22 9 99 0 = (410810, 7596788) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG77_22_22_9_0 root_projectionUG77_22_22_9_0 cm_projectionUG77_22_22_9_0 rl_projectionUG77_22_22_9_0
  rw [show 22 + 99 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG77_22_22_9_0_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG77_22_22_9_0_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG77_22_22_9_0_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG77_22_22_9_0_3]
  exact projectionUG77_22_22_9_0_4
private def cML_projectionUG77_22_22_9_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_projectionUG77_22_22_9_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137]
private theorem cMF_projectionUG77_22_22_9_9 : cFastB 22 22 9 99 22 22 = 140 := by decide +kernel
private theorem root_projectionUG77_22_22_9_9 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_projectionUG77_22_22_9_9 : buildCMid 22 22 9 99 (nmin (77 + 1) 22) 0 = cML_projectionUG77_22_22_9_9 := by decide +kernel
private theorem rl_projectionUG77_22_22_9_9 : buildRInf 9 140 200 1 = rIL_projectionUG77_22_22_9_9 := by decide +kernel
private theorem projectionUG77_22_22_9_9_0 : pluckerChunk 77 22 22 9 99 9 11 cML_projectionUG77_22_22_9_9 rIL_projectionUG77_22_22_9_9 140 26 95 0 0 = (92874, 1142249) := by decide +kernel
private theorem projectionUG77_22_22_9_9_1 : pluckerChunk 77 22 22 9 99 9 11 cML_projectionUG77_22_22_9_9 rIL_projectionUG77_22_22_9_9 140 26 69 92874 1142249 = (231896, 4966095) := by decide +kernel
private theorem projectionUG77_22_22_9_9_2 : pluckerChunk 77 22 22 9 99 9 11 cML_projectionUG77_22_22_9_9 rIL_projectionUG77_22_22_9_9 140 26 43 231896 4966095 = (276903, 7256964) := by decide +kernel
private theorem projectionUG77_22_22_9_9_3 : pluckerChunk 77 22 22 9 99 9 11 cML_projectionUG77_22_22_9_9 rIL_projectionUG77_22_22_9_9 140 26 17 276903 7256964 = (277092, 7270597) := by decide +kernel
private theorem projectionUG77_22_22_9_9_4 : pluckerChunk 77 22 22 9 99 9 11 cML_projectionUG77_22_22_9_9 rIL_projectionUG77_22_22_9_9 140 17 0 277092 7270597 = (277092, 7270597) := by decide +kernel
theorem projectionUG77_22_22_9_9 : pluckerUGFast 77 22 22 9 99 9 = (277092, 7270597) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG77_22_22_9_9 root_projectionUG77_22_22_9_9 cm_projectionUG77_22_22_9_9 rl_projectionUG77_22_22_9_9
  rw [show 22 + 99 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG77_22_22_9_9_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG77_22_22_9_9_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG77_22_22_9_9_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG77_22_22_9_9_3]
  exact projectionUG77_22_22_9_9_4
theorem projectionStats78_22_22_9 : triStatsFast 78 22 22 9 = (9520, 421925, 132910) := by decide +kernel

private theorem projectionRank57_78_22_22_9_0 : triRankChunk 57 22 22 9 70 9 0 = 152985 := by decide +kernel
private theorem projectionRank57_78_22_22_9_1 : triRankChunk 57 22 22 9 9 0 152985 = 161400 := by decide +kernel
theorem projectionRank57_78_22_22_9 : triRankFastB 57 78 22 22 9 = 161400 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, projectionRank57_78_22_22_9_0]
  exact projectionRank57_78_22_22_9_1
private def cML_projectionUG78_22_22_9_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_projectionUG78_22_22_9_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137]
private theorem cMF_projectionUG78_22_22_9_5 : cFastB 22 22 9 100 22 22 = 140 := by decide +kernel
private theorem root_projectionUG78_22_22_9_5 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_projectionUG78_22_22_9_5 : buildCMid 22 22 9 100 (nmin (78 + 1) 22) 0 = cML_projectionUG78_22_22_9_5 := by decide +kernel
private theorem rl_projectionUG78_22_22_9_5 : buildRInf 5 140 200 1 = rIL_projectionUG78_22_22_9_5 := by decide +kernel
private theorem projectionUG78_22_22_9_5_0 : pluckerChunk 78 22 22 9 100 5 11 cML_projectionUG78_22_22_9_5 rIL_projectionUG78_22_22_9_5 140 26 96 0 0 = (101191, 831587) := by decide +kernel
private theorem projectionUG78_22_22_9_5_1 : pluckerChunk 78 22 22 9 100 5 11 cML_projectionUG78_22_22_9_5 rIL_projectionUG78_22_22_9_5 140 26 70 101191 831587 = (261425, 4486075) := by decide +kernel
private theorem projectionUG78_22_22_9_5_2 : pluckerChunk 78 22 22 9 100 5 11 cML_projectionUG78_22_22_9_5 rIL_projectionUG78_22_22_9_5 140 26 44 261425 4486075 = (327140, 7579286) := by decide +kernel
private theorem projectionUG78_22_22_9_5_3 : pluckerChunk 78 22 22 9 100 5 11 cML_projectionUG78_22_22_9_5 rIL_projectionUG78_22_22_9_5 140 26 18 327140 7579286 = (329998, 7770558) := by decide +kernel
private theorem projectionUG78_22_22_9_5_4 : pluckerChunk 78 22 22 9 100 5 11 cML_projectionUG78_22_22_9_5 rIL_projectionUG78_22_22_9_5 140 18 0 329998 7770558 = (329998, 7770558) := by decide +kernel
theorem projectionUG78_22_22_9_5 : pluckerUGFast 78 22 22 9 100 5 = (329998, 7770558) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG78_22_22_9_5 root_projectionUG78_22_22_9_5 cm_projectionUG78_22_22_9_5 rl_projectionUG78_22_22_9_5
  rw [show 22 + 100 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_22_22_9_5_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_22_22_9_5_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_22_22_9_5_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_22_22_9_5_3]
  exact projectionUG78_22_22_9_5_4
private def cML_projectionUG78_22_22_9_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_projectionUG78_22_22_9_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem cMF_projectionUG78_22_22_9_7 : cFastB 22 22 9 100 22 22 = 140 := by decide +kernel
private theorem root_projectionUG78_22_22_9_7 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_projectionUG78_22_22_9_7 : buildCMid 22 22 9 100 (nmin (78 + 1) 22) 0 = cML_projectionUG78_22_22_9_7 := by decide +kernel
private theorem rl_projectionUG78_22_22_9_7 : buildRInf 7 140 200 1 = rIL_projectionUG78_22_22_9_7 := by decide +kernel
private theorem projectionUG78_22_22_9_7_0 : pluckerChunk 78 22 22 9 100 7 11 cML_projectionUG78_22_22_9_7 rIL_projectionUG78_22_22_9_7 140 26 96 0 0 = (97837, 1004358) := by decide +kernel
private theorem projectionUG78_22_22_9_7_1 : pluckerChunk 78 22 22 9 100 7 11 cML_projectionUG78_22_22_9_7 rIL_projectionUG78_22_22_9_7 140 26 70 97837 1004358 = (248710, 4826757) := by decide +kernel
private theorem projectionUG78_22_22_9_7_2 : pluckerChunk 78 22 22 9 100 7 11 cML_projectionUG78_22_22_9_7 rIL_projectionUG78_22_22_9_7 140 26 44 248710 4826757 = (305098, 7607543) := by decide +kernel
private theorem projectionUG78_22_22_9_7_3 : pluckerChunk 78 22 22 9 100 7 11 cML_projectionUG78_22_22_9_7 rIL_projectionUG78_22_22_9_7 140 26 18 305098 7607543 = (306250, 7687611) := by decide +kernel
private theorem projectionUG78_22_22_9_7_4 : pluckerChunk 78 22 22 9 100 7 11 cML_projectionUG78_22_22_9_7 rIL_projectionUG78_22_22_9_7 140 18 0 306250 7687611 = (306250, 7687611) := by decide +kernel
theorem projectionUG78_22_22_9_7 : pluckerUGFast 78 22 22 9 100 7 = (306250, 7687611) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG78_22_22_9_7 root_projectionUG78_22_22_9_7 cm_projectionUG78_22_22_9_7 rl_projectionUG78_22_22_9_7
  rw [show 22 + 100 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_22_22_9_7_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_22_22_9_7_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_22_22_9_7_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_22_22_9_7_3]
  exact projectionUG78_22_22_9_7_4
private def cML_projectionUG78_22_22_9_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_projectionUG78_22_22_9_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124]
private theorem cMF_projectionUG78_22_22_9_10 : cFastB 22 22 9 100 22 22 = 140 := by decide +kernel
private theorem root_projectionUG78_22_22_9_10 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_projectionUG78_22_22_9_10 : buildCMid 22 22 9 100 (nmin (78 + 1) 22) 0 = cML_projectionUG78_22_22_9_10 := by decide +kernel
private theorem rl_projectionUG78_22_22_9_10 : buildRInf 10 140 200 1 = rIL_projectionUG78_22_22_9_10 := by decide +kernel
private theorem projectionUG78_22_22_9_10_0 : pluckerChunk 78 22 22 9 100 10 11 cML_projectionUG78_22_22_9_10 rIL_projectionUG78_22_22_9_10 140 26 96 0 0 = (92854, 1235928) := by decide +kernel
private theorem projectionUG78_22_22_9_10_1 : pluckerChunk 78 22 22 9 100 10 11 cML_projectionUG78_22_22_9_10 rIL_projectionUG78_22_22_9_10 140 26 70 92854 1235928 = (231642, 5201578) := by decide +kernel
private theorem projectionUG78_22_22_9_10_2 : pluckerChunk 78 22 22 9 100 10 11 cML_projectionUG78_22_22_9_10 rIL_projectionUG78_22_22_9_10 140 26 44 231642 5201578 = (276415, 7528031) := by decide +kernel
private theorem projectionUG78_22_22_9_10_3 : pluckerChunk 78 22 22 9 100 10 11 cML_projectionUG78_22_22_9_10 rIL_projectionUG78_22_22_9_10 140 26 18 276415 7528031 = (276578, 7539980) := by decide +kernel
private theorem projectionUG78_22_22_9_10_4 : pluckerChunk 78 22 22 9 100 10 11 cML_projectionUG78_22_22_9_10 rIL_projectionUG78_22_22_9_10 140 18 0 276578 7539980 = (276578, 7539980) := by decide +kernel
theorem projectionUG78_22_22_9_10 : pluckerUGFast 78 22 22 9 100 10 = (276578, 7539980) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG78_22_22_9_10 root_projectionUG78_22_22_9_10 cm_projectionUG78_22_22_9_10 rl_projectionUG78_22_22_9_10
  rw [show 22 + 100 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_22_22_9_10_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_22_22_9_10_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_22_22_9_10_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_22_22_9_10_3]
  exact projectionUG78_22_22_9_10_4
theorem projectionStats78_23_23_8 : triStatsFast 78 23 23 8 = (9720, 432960, 138540) := by decide +kernel

private theorem projectionRank57_78_23_23_8_0 : triRankChunk 57 23 23 8 70 9 0 = 155348 := by decide +kernel
private theorem projectionRank57_78_23_23_8_1 : triRankChunk 57 23 23 8 9 0 155348 = 163763 := by decide +kernel
theorem projectionRank57_78_23_23_8 : triRankFastB 57 78 23 23 8 = 163763 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, projectionRank57_78_23_23_8_0]
  exact projectionRank57_78_23_23_8_1
private def cML_projectionUG78_23_23_8_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_projectionUG78_23_23_8_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem cMF_projectionUG78_23_23_8_1 : cFastB 23 23 8 101 23 23 = 144 := by decide +kernel
private theorem root_projectionUG78_23_23_8_1 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_projectionUG78_23_23_8_1 : buildCMid 23 23 8 101 (nmin (78 + 1) 23) 0 = cML_projectionUG78_23_23_8_1 := by decide +kernel
private theorem rl_projectionUG78_23_23_8_1 : buildRInf 1 144 200 1 = rIL_projectionUG78_23_23_8_1 := by decide +kernel
private theorem projectionUG78_23_23_8_1_0 : pluckerChunk 78 23 23 8 101 1 12 cML_projectionUG78_23_23_8_1 rIL_projectionUG78_23_23_8_1 144 26 98 0 0 = (107589, 437930) := by decide +kernel
private theorem projectionUG78_23_23_8_1_1 : pluckerChunk 78 23 23 8 101 1 12 cML_projectionUG78_23_23_8_1 rIL_projectionUG78_23_23_8_1 144 26 72 107589 437930 = (298276, 3426476) := by decide +kernel
private theorem projectionUG78_23_23_8_1_2 : pluckerChunk 78 23 23 8 101 1 12 cML_projectionUG78_23_23_8_1 rIL_projectionUG78_23_23_8_1 144 26 46 298276 3426476 = (393644, 7220968) := by decide +kernel
private theorem projectionUG78_23_23_8_1_3 : pluckerChunk 78 23 23 8 101 1 12 cML_projectionUG78_23_23_8_1 rIL_projectionUG78_23_23_8_1 144 26 20 393644 7220968 = (406934, 8023538) := by decide +kernel
private theorem projectionUG78_23_23_8_1_4 : pluckerChunk 78 23 23 8 101 1 12 cML_projectionUG78_23_23_8_1 rIL_projectionUG78_23_23_8_1 144 20 0 406934 8023538 = (406934, 8023538) := by decide +kernel
theorem projectionUG78_23_23_8_1 : pluckerUGFast 78 23 23 8 101 1 = (406934, 8023538) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG78_23_23_8_1 root_projectionUG78_23_23_8_1 cm_projectionUG78_23_23_8_1 rl_projectionUG78_23_23_8_1
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_1_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_1_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_1_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_1_3]
  exact projectionUG78_23_23_8_1_4
private def cML_projectionUG78_23_23_8_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_projectionUG78_23_23_8_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135]
private theorem cMF_projectionUG78_23_23_8_2 : cFastB 23 23 8 101 23 23 = 144 := by decide +kernel
private theorem root_projectionUG78_23_23_8_2 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_projectionUG78_23_23_8_2 : buildCMid 23 23 8 101 (nmin (78 + 1) 23) 0 = cML_projectionUG78_23_23_8_2 := by decide +kernel
private theorem rl_projectionUG78_23_23_8_2 : buildRInf 2 144 200 1 = rIL_projectionUG78_23_23_8_2 := by decide +kernel
private theorem projectionUG78_23_23_8_2_0 : pluckerChunk 78 23 23 8 101 2 12 cML_projectionUG78_23_23_8_2 rIL_projectionUG78_23_23_8_2 144 26 98 0 0 = (105878, 541838) := by decide +kernel
private theorem projectionUG78_23_23_8_2_1 : pluckerChunk 78 23 23 8 101 2 12 cML_projectionUG78_23_23_8_2 rIL_projectionUG78_23_23_8_2 144 26 72 105878 541838 = (289230, 3758652) := by decide +kernel
private theorem projectionUG78_23_23_8_2_2 : pluckerChunk 78 23 23 8 101 2 12 cML_projectionUG78_23_23_8_2 rIL_projectionUG78_23_23_8_2 144 26 46 289230 3758652 = (376409, 7406327) := by decide +kernel
private theorem projectionUG78_23_23_8_2_3 : pluckerChunk 78 23 23 8 101 2 12 cML_projectionUG78_23_23_8_2 rIL_projectionUG78_23_23_8_2 144 26 20 376409 7406327 = (385862, 7993615) := by decide +kernel
private theorem projectionUG78_23_23_8_2_4 : pluckerChunk 78 23 23 8 101 2 12 cML_projectionUG78_23_23_8_2 rIL_projectionUG78_23_23_8_2 144 20 0 385862 7993615 = (385862, 7993615) := by decide +kernel
theorem projectionUG78_23_23_8_2 : pluckerUGFast 78 23 23 8 101 2 = (385862, 7993615) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG78_23_23_8_2 root_projectionUG78_23_23_8_2 cm_projectionUG78_23_23_8_2 rl_projectionUG78_23_23_8_2
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_2_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_2_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_2_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_2_3]
  exact projectionUG78_23_23_8_2_4
private def cML_projectionUG78_23_23_8_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_projectionUG78_23_23_8_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138]
private theorem cMF_projectionUG78_23_23_8_3 : cFastB 23 23 8 101 23 23 = 144 := by decide +kernel
private theorem root_projectionUG78_23_23_8_3 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_projectionUG78_23_23_8_3 : buildCMid 23 23 8 101 (nmin (78 + 1) 23) 0 = cML_projectionUG78_23_23_8_3 := by decide +kernel
private theorem rl_projectionUG78_23_23_8_3 : buildRInf 3 144 200 1 = rIL_projectionUG78_23_23_8_3 := by decide +kernel
private theorem projectionUG78_23_23_8_3_0 : pluckerChunk 78 23 23 8 101 3 12 cML_projectionUG78_23_23_8_3 rIL_projectionUG78_23_23_8_3 144 26 98 0 0 = (104198, 640363) := by decide +kernel
private theorem projectionUG78_23_23_8_3_1 : pluckerChunk 78 23 23 8 101 3 12 cML_projectionUG78_23_23_8_3 rIL_projectionUG78_23_23_8_3 144 26 72 104198 640363 = (280975, 4041092) := by decide +kernel
private theorem projectionUG78_23_23_8_3_2 : pluckerChunk 78 23 23 8 101 3 12 cML_projectionUG78_23_23_8_3 rIL_projectionUG78_23_23_8_3 144 26 46 280975 4041092 = (361060, 7533259) := by decide +kernel
private theorem projectionUG78_23_23_8_3_3 : pluckerChunk 78 23 23 8 101 3 12 cML_projectionUG78_23_23_8_3 rIL_projectionUG78_23_23_8_3 144 26 20 361060 7533259 = (367716, 7957357) := by decide +kernel
private theorem projectionUG78_23_23_8_3_4 : pluckerChunk 78 23 23 8 101 3 12 cML_projectionUG78_23_23_8_3 rIL_projectionUG78_23_23_8_3 144 20 0 367716 7957357 = (367716, 7957357) := by decide +kernel
theorem projectionUG78_23_23_8_3 : pluckerUGFast 78 23 23 8 101 3 = (367716, 7957357) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG78_23_23_8_3 root_projectionUG78_23_23_8_3 cm_projectionUG78_23_23_8_3 rl_projectionUG78_23_23_8_3
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_3_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_3_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_3_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_3_3]
  exact projectionUG78_23_23_8_3_4
private def cML_projectionUG78_23_23_8_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_projectionUG78_23_23_8_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133]
private theorem cMF_projectionUG78_23_23_8_6 : cFastB 23 23 8 101 23 23 = 144 := by decide +kernel
private theorem root_projectionUG78_23_23_8_6 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_projectionUG78_23_23_8_6 : buildCMid 23 23 8 101 (nmin (78 + 1) 23) 0 = cML_projectionUG78_23_23_8_6 := by decide +kernel
private theorem rl_projectionUG78_23_23_8_6 : buildRInf 6 144 200 1 = rIL_projectionUG78_23_23_8_6 := by decide +kernel
private theorem projectionUG78_23_23_8_6_0 : pluckerChunk 78 23 23 8 101 6 12 cML_projectionUG78_23_23_8_6 rIL_projectionUG78_23_23_8_6 144 26 98 0 0 = (99219, 912153) := by decide +kernel
private theorem projectionUG78_23_23_8_6_1 : pluckerChunk 78 23 23 8 101 6 12 cML_projectionUG78_23_23_8_6 rIL_projectionUG78_23_23_8_6 144 26 72 99219 912153 = (259626, 4682559) := by decide +kernel
private theorem projectionUG78_23_23_8_6_2 : pluckerChunk 78 23 23 8 101 6 12 cML_projectionUG78_23_23_8_6 rIL_projectionUG78_23_23_8_6 144 26 46 259626 4682559 = (322835, 7697613) := by decide +kernel
private theorem projectionUG78_23_23_8_6_3 : pluckerChunk 78 23 23 8 101 6 12 cML_projectionUG78_23_23_8_6 rIL_projectionUG78_23_23_8_6 144 26 20 322835 7697613 = (324880, 7836512) := by decide +kernel
private theorem projectionUG78_23_23_8_6_4 : pluckerChunk 78 23 23 8 101 6 12 cML_projectionUG78_23_23_8_6 rIL_projectionUG78_23_23_8_6 144 20 0 324880 7836512 = (324880, 7836512) := by decide +kernel
theorem projectionUG78_23_23_8_6 : pluckerUGFast 78 23 23 8 101 6 = (324880, 7836512) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG78_23_23_8_6 root_projectionUG78_23_23_8_6 cm_projectionUG78_23_23_8_6 rl_projectionUG78_23_23_8_6
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_6_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_6_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_6_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_6_3]
  exact projectionUG78_23_23_8_6_4
private def cML_projectionUG78_23_23_8_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_projectionUG78_23_23_8_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141]
private theorem cMF_projectionUG78_23_23_8_7 : cFastB 23 23 8 101 23 23 = 144 := by decide +kernel
private theorem root_projectionUG78_23_23_8_7 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_projectionUG78_23_23_8_7 : buildCMid 23 23 8 101 (nmin (78 + 1) 23) 0 = cML_projectionUG78_23_23_8_7 := by decide +kernel
private theorem rl_projectionUG78_23_23_8_7 : buildRInf 7 144 200 1 = rIL_projectionUG78_23_23_8_7 := by decide +kernel
private theorem projectionUG78_23_23_8_7_0 : pluckerChunk 78 23 23 8 101 7 12 cML_projectionUG78_23_23_8_7 rIL_projectionUG78_23_23_8_7 144 26 98 0 0 = (97567, 995676) := by decide +kernel
private theorem projectionUG78_23_23_8_7_1 : pluckerChunk 78 23 23 8 101 7 12 cML_projectionUG78_23_23_8_7 rIL_projectionUG78_23_23_8_7 144 26 72 97567 995676 = (253334, 4846173) := by decide +kernel
private theorem projectionUG78_23_23_8_7_2 : pluckerChunk 78 23 23 8 101 7 12 cML_projectionUG78_23_23_8_7 rIL_projectionUG78_23_23_8_7 144 26 46 253334 4846173 = (311932, 7704047) := by decide +kernel
private theorem projectionUG78_23_23_8_7_3 : pluckerChunk 78 23 23 8 101 7 12 cML_projectionUG78_23_23_8_7 rIL_projectionUG78_23_23_8_7 144 26 20 311932 7704047 = (313220, 7793178) := by decide +kernel
private theorem projectionUG78_23_23_8_7_4 : pluckerChunk 78 23 23 8 101 7 12 cML_projectionUG78_23_23_8_7 rIL_projectionUG78_23_23_8_7 144 20 0 313220 7793178 = (313220, 7793178) := by decide +kernel
theorem projectionUG78_23_23_8_7 : pluckerUGFast 78 23 23 8 101 7 = (313220, 7793178) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG78_23_23_8_7 root_projectionUG78_23_23_8_7 cm_projectionUG78_23_23_8_7 rl_projectionUG78_23_23_8_7
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_7_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_7_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_7_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_7_3]
  exact projectionUG78_23_23_8_7_4
private def cML_projectionUG78_23_23_8_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_projectionUG78_23_23_8_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132]
private theorem cMF_projectionUG78_23_23_8_8 : cFastB 23 23 8 101 23 23 = 144 := by decide +kernel
private theorem root_projectionUG78_23_23_8_8 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_projectionUG78_23_23_8_8 : buildCMid 23 23 8 101 (nmin (78 + 1) 23) 0 = cML_projectionUG78_23_23_8_8 := by decide +kernel
private theorem rl_projectionUG78_23_23_8_8 : buildRInf 8 144 200 1 = rIL_projectionUG78_23_23_8_8 := by decide +kernel
private theorem projectionUG78_23_23_8_8_0 : pluckerChunk 78 23 23 8 101 8 12 cML_projectionUG78_23_23_8_8 rIL_projectionUG78_23_23_8_8 144 26 98 0 0 = (95918, 1075735) := by decide +kernel
private theorem projectionUG78_23_23_8_8_1 : pluckerChunk 78 23 23 8 101 8 12 cML_projectionUG78_23_23_8_8 rIL_projectionUG78_23_23_8_8 144 26 72 95918 1075735 = (247337, 4990871) := by decide +kernel
private theorem projectionUG78_23_23_8_8_2 : pluckerChunk 78 23 23 8 101 8 12 cML_projectionUG78_23_23_8_8 rIL_projectionUG78_23_23_8_8 144 26 46 247337 4990871 = (301673, 7693693) := by decide +kernel
private theorem projectionUG78_23_23_8_8_3 : pluckerChunk 78 23 23 8 101 8 12 cML_projectionUG78_23_23_8_8 rIL_projectionUG78_23_23_8_8 144 26 20 301673 7693693 = (302439, 7747667) := by decide +kernel
private theorem projectionUG78_23_23_8_8_4 : pluckerChunk 78 23 23 8 101 8 12 cML_projectionUG78_23_23_8_8 rIL_projectionUG78_23_23_8_8 144 20 0 302439 7747667 = (302439, 7747667) := by decide +kernel
theorem projectionUG78_23_23_8_8 : pluckerUGFast 78 23 23 8 101 8 = (302439, 7747667) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG78_23_23_8_8 root_projectionUG78_23_23_8_8 cm_projectionUG78_23_23_8_8 rl_projectionUG78_23_23_8_8
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_8_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_8_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_8_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, projectionUG78_23_23_8_8_3]
  exact projectionUG78_23_23_8_8_4

end Koala7000.MiddleBanks
