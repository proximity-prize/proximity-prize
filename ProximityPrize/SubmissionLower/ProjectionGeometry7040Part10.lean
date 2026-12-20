import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part1
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats71_20_20_7 : triStatsFast 71 20 20 7 = (6944, 280028, 86128) := by decide +kernel

private theorem projectionRank52_71_20_20_7_0 : triRankChunk 52 20 20 7 70 2 0 = 107791 := by decide +kernel
private theorem projectionRank52_71_20_20_7_1 : triRankChunk 52 20 20 7 2 0 107791 = 107996 := by decide +kernel
theorem projectionRank52_71_20_20_7 : triRankFastB 52 71 20 20 7 = 107996 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, projectionRank52_71_20_20_7_0]
  exact projectionRank52_71_20_20_7_1
private def cML_projectionUG71_20_20_7_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_projectionUG71_20_20_7_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem cMF_projectionUG71_20_20_7_0 : cFastB 20 20 7 91 20 20 = 112 := by decide +kernel
private theorem root_projectionUG71_20_20_7_0 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_projectionUG71_20_20_7_0 : buildCMid 20 20 7 91 (nmin (71 + 1) 20) 0 = cML_projectionUG71_20_20_7_0 := by decide +kernel
private theorem rl_projectionUG71_20_20_7_0 : buildRInf 0 112 200 1 = rIL_projectionUG71_20_20_7_0 := by decide +kernel
private theorem projectionUG71_20_20_7_0_0 : pluckerChunk 71 20 20 7 91 0 10 cML_projectionUG71_20_20_7_0 rIL_projectionUG71_20_20_7_0 112 26 85 0 0 = (89554, 294029) := by decide +kernel
private theorem projectionUG71_20_20_7_0_1 : pluckerChunk 71 20 20 7 91 0 10 cML_projectionUG71_20_20_7_0 rIL_projectionUG71_20_20_7_0 112 26 59 89554 294029 = (220070, 2388073) := by decide +kernel
private theorem projectionUG71_20_20_7_0_2 : pluckerChunk 71 20 20 7 91 0 10 cML_projectionUG71_20_20_7_0 rIL_projectionUG71_20_20_7_0 112 26 33 220070 2388073 = (275868, 4611996) := by decide +kernel
private theorem projectionUG71_20_20_7_0_3 : pluckerChunk 71 20 20 7 91 0 10 cML_projectionUG71_20_20_7_0 rIL_projectionUG71_20_20_7_0 112 26 7 275868 4611996 = (279270, 4813651) := by decide +kernel
private theorem projectionUG71_20_20_7_0_4 : pluckerChunk 71 20 20 7 91 0 10 cML_projectionUG71_20_20_7_0 rIL_projectionUG71_20_20_7_0 112 7 0 279270 4813651 = (279270, 4813651) := by decide +kernel
theorem projectionUG71_20_20_7_0 : pluckerUGFast 71 20 20 7 91 0 = (279270, 4813651) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG71_20_20_7_0 root_projectionUG71_20_20_7_0 cm_projectionUG71_20_20_7_0 rl_projectionUG71_20_20_7_0
  rw [show 20 + 91 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_20_20_7_0_0]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_20_20_7_0_1]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_20_20_7_0_2]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_20_20_7_0_3]
  exact projectionUG71_20_20_7_0_4
private def cML_projectionUG71_20_20_7_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_projectionUG71_20_20_7_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem cMF_projectionUG71_20_20_7_13 : cFastB 20 20 7 91 20 20 = 112 := by decide +kernel
private theorem root_projectionUG71_20_20_7_13 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_projectionUG71_20_20_7_13 : buildCMid 20 20 7 91 (nmin (71 + 1) 20) 0 = cML_projectionUG71_20_20_7_13 := by decide +kernel
private theorem rl_projectionUG71_20_20_7_13 : buildRInf 13 112 200 1 = rIL_projectionUG71_20_20_7_13 := by decide +kernel
private theorem projectionUG71_20_20_7_13_0 : pluckerChunk 71 20 20 7 91 13 10 cML_projectionUG71_20_20_7_13 rIL_projectionUG71_20_20_7_13 112 26 85 0 0 = (69247, 1169884) := by decide +kernel
private theorem projectionUG71_20_20_7_13_1 : pluckerChunk 71 20 20 7 91 13 10 cML_projectionUG71_20_20_7_13 rIL_projectionUG71_20_20_7_13 112 26 59 69247 1169884 = (148261, 3779660) := by decide +kernel
private theorem projectionUG71_20_20_7_13_2 : pluckerChunk 71 20 20 7 91 13 10 cML_projectionUG71_20_20_7_13 rIL_projectionUG71_20_20_7_13 112 26 33 148261 3779660 = (159907, 4405945) := by decide +kernel
private theorem projectionUG71_20_20_7_13_3 : pluckerChunk 71 20 20 7 91 13 10 cML_projectionUG71_20_20_7_13 rIL_projectionUG71_20_20_7_13 112 26 7 159907 4405945 = (159907, 4405945) := by decide +kernel
private theorem projectionUG71_20_20_7_13_4 : pluckerChunk 71 20 20 7 91 13 10 cML_projectionUG71_20_20_7_13 rIL_projectionUG71_20_20_7_13 112 7 0 159907 4405945 = (159907, 4405945) := by decide +kernel
theorem projectionUG71_20_20_7_13 : pluckerUGFast 71 20 20 7 91 13 = (159907, 4405945) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG71_20_20_7_13 root_projectionUG71_20_20_7_13 cm_projectionUG71_20_20_7_13 rl_projectionUG71_20_20_7_13
  rw [show 20 + 91 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_20_20_7_13_0]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_20_20_7_13_1]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_20_20_7_13_2]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_20_20_7_13_3]
  exact projectionUG71_20_20_7_13_4
theorem projectionStats71_21_21_8 : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel

private theorem projectionRank52_71_21_21_8_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem projectionRank52_71_21_21_8_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
theorem projectionRank52_71_21_21_8 : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, projectionRank52_71_21_21_8_0]
  exact projectionRank52_71_21_21_8_1
private def cML_projectionUG71_21_21_8_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_projectionUG71_21_21_8_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_projectionUG71_21_21_8_0 : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_projectionUG71_21_21_8_0 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_projectionUG71_21_21_8_0 : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_projectionUG71_21_21_8_0 := by decide +kernel
private theorem rl_projectionUG71_21_21_8_0 : buildRInf 0 126 200 1 = rIL_projectionUG71_21_21_8_0 := by decide +kernel
private theorem projectionUG71_21_21_8_0_0 : pluckerChunk 71 21 21 8 92 0 11 cML_projectionUG71_21_21_8_0 rIL_projectionUG71_21_21_8_0 126 26 87 0 0 = (94516, 294947) := by decide +kernel
private theorem projectionUG71_21_21_8_0_1 : pluckerChunk 71 21 21 8 92 0 11 cML_projectionUG71_21_21_8_0 rIL_projectionUG71_21_21_8_0 126 26 61 94516 294947 = (243598, 2520412) := by decide +kernel
private theorem projectionUG71_21_21_8_0_2 : pluckerChunk 71 21 21 8 92 0 11 cML_projectionUG71_21_21_8_0 rIL_projectionUG71_21_21_8_0 126 26 35 243598 2520412 = (309172, 5050697) := by decide +kernel
private theorem projectionUG71_21_21_8_0_3 : pluckerChunk 71 21 21 8 92 0 11 cML_projectionUG71_21_21_8_0 rIL_projectionUG71_21_21_8_0 126 26 9 309172 5050697 = (313918, 5326452) := by decide +kernel
private theorem projectionUG71_21_21_8_0_4 : pluckerChunk 71 21 21 8 92 0 11 cML_projectionUG71_21_21_8_0 rIL_projectionUG71_21_21_8_0 126 9 0 313918 5326452 = (313918, 5326452) := by decide +kernel
theorem projectionUG71_21_21_8_0 : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG71_21_21_8_0 root_projectionUG71_21_21_8_0 cm_projectionUG71_21_21_8_0 rl_projectionUG71_21_21_8_0
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_21_21_8_0_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_21_21_8_0_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_21_21_8_0_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_21_21_8_0_3]
  exact projectionUG71_21_21_8_0_4
private def cML_projectionUG71_21_21_8_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_projectionUG71_21_21_8_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_projectionUG71_21_21_8_2 : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_projectionUG71_21_21_8_2 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_projectionUG71_21_21_8_2 : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_projectionUG71_21_21_8_2 := by decide +kernel
private theorem rl_projectionUG71_21_21_8_2 : buildRInf 2 126 200 1 = rIL_projectionUG71_21_21_8_2 := by decide +kernel
private theorem projectionUG71_21_21_8_2_0 : pluckerChunk 71 21 21 8 92 2 11 cML_projectionUG71_21_21_8_2 rIL_projectionUG71_21_21_8_2 126 26 87 0 0 = (91079, 482358) := by decide +kernel
private theorem projectionUG71_21_21_8_2_1 : pluckerChunk 71 21 21 8 92 2 11 cML_projectionUG71_21_21_8_2 rIL_projectionUG71_21_21_8_2 126 26 61 91079 482358 = (226043, 3049620) := by decide +kernel
private theorem projectionUG71_21_21_8_2_2 : pluckerChunk 71 21 21 8 92 2 11 cML_projectionUG71_21_21_8_2 rIL_projectionUG71_21_21_8_2 126 26 35 226043 3049620 = (276589, 5204221) := by decide +kernel
private theorem projectionUG71_21_21_8_2_3 : pluckerChunk 71 21 21 8 92 2 11 cML_projectionUG71_21_21_8_2 rIL_projectionUG71_21_21_8_2 126 26 9 276589 5204221 = (277964, 5289605) := by decide +kernel
private theorem projectionUG71_21_21_8_2_4 : pluckerChunk 71 21 21 8 92 2 11 cML_projectionUG71_21_21_8_2 rIL_projectionUG71_21_21_8_2 126 9 0 277964 5289605 = (277964, 5289605) := by decide +kernel
theorem projectionUG71_21_21_8_2 : pluckerUGFast 71 21 21 8 92 2 = (277964, 5289605) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG71_21_21_8_2 root_projectionUG71_21_21_8_2 cm_projectionUG71_21_21_8_2 rl_projectionUG71_21_21_8_2
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_21_21_8_2_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_21_21_8_2_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_21_21_8_2_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_21_21_8_2_3]
  exact projectionUG71_21_21_8_2_4
private def cML_projectionUG71_21_21_8_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_projectionUG71_21_21_8_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117]
private theorem cMF_projectionUG71_21_21_8_8 : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_projectionUG71_21_21_8_8 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_projectionUG71_21_21_8_8 : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_projectionUG71_21_21_8_8 := by decide +kernel
private theorem rl_projectionUG71_21_21_8_8 : buildRInf 8 126 200 1 = rIL_projectionUG71_21_21_8_8 := by decide +kernel
private theorem projectionUG71_21_21_8_8_0 : pluckerChunk 71 21 21 8 92 8 11 cML_projectionUG71_21_21_8_8 rIL_projectionUG71_21_21_8_8 126 26 87 0 0 = (81223, 938147) := by decide +kernel
private theorem projectionUG71_21_21_8_8_1 : pluckerChunk 71 21 21 8 92 8 11 cML_projectionUG71_21_21_8_8 rIL_projectionUG71_21_21_8_8 126 26 61 81223 938147 = (188577, 3858298) := by decide +kernel
private theorem projectionUG71_21_21_8_8_2 : pluckerChunk 71 21 21 8 92 8 11 cML_projectionUG71_21_21_8_8 rIL_projectionUG71_21_21_8_8 126 26 35 188577 3858298 = (213843, 5102488) := by decide +kernel
private theorem projectionUG71_21_21_8_8_3 : pluckerChunk 71 21 21 8 92 8 11 cML_projectionUG71_21_21_8_8 rIL_projectionUG71_21_21_8_8 126 26 9 213843 5102488 = (213843, 5102488) := by decide +kernel
private theorem projectionUG71_21_21_8_8_4 : pluckerChunk 71 21 21 8 92 8 11 cML_projectionUG71_21_21_8_8 rIL_projectionUG71_21_21_8_8 126 9 0 213843 5102488 = (213843, 5102488) := by decide +kernel
theorem projectionUG71_21_21_8_8 : pluckerUGFast 71 21 21 8 92 8 = (213843, 5102488) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG71_21_21_8_8 root_projectionUG71_21_21_8_8 cm_projectionUG71_21_21_8_8 rl_projectionUG71_21_21_8_8
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_21_21_8_8_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_21_21_8_8_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_21_21_8_8_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_21_21_8_8_3]
  exact projectionUG71_21_21_8_8_4
private def cML_projectionUG71_21_21_8_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_projectionUG71_21_21_8_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121]
private theorem cMF_projectionUG71_21_21_8_9 : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_projectionUG71_21_21_8_9 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_projectionUG71_21_21_8_9 : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_projectionUG71_21_21_8_9 := by decide +kernel
private theorem rl_projectionUG71_21_21_8_9 : buildRInf 9 126 200 1 = rIL_projectionUG71_21_21_8_9 := by decide +kernel
private theorem projectionUG71_21_21_8_9_0 : pluckerChunk 71 21 21 8 92 9 11 cML_projectionUG71_21_21_8_9 rIL_projectionUG71_21_21_8_9 126 26 87 0 0 = (79624, 1000668) := by decide +kernel
private theorem projectionUG71_21_21_8_9_1 : pluckerChunk 71 21 21 8 92 9 11 cML_projectionUG71_21_21_8_9 rIL_projectionUG71_21_21_8_9 126 26 61 79624 1000668 = (183442, 3932077) := by decide +kernel
private theorem projectionUG71_21_21_8_9_2 : pluckerChunk 71 21 21 8 92 9 11 cML_projectionUG71_21_21_8_9 rIL_projectionUG71_21_21_8_9 126 26 35 183442 3932077 = (206060, 5063397) := by decide +kernel
private theorem projectionUG71_21_21_8_9_3 : pluckerChunk 71 21 21 8 92 9 11 cML_projectionUG71_21_21_8_9 rIL_projectionUG71_21_21_8_9 126 26 9 206060 5063397 = (206060, 5063397) := by decide +kernel
private theorem projectionUG71_21_21_8_9_4 : pluckerChunk 71 21 21 8 92 9 11 cML_projectionUG71_21_21_8_9 rIL_projectionUG71_21_21_8_9 126 9 0 206060 5063397 = (206060, 5063397) := by decide +kernel
theorem projectionUG71_21_21_8_9 : pluckerUGFast 71 21 21 8 92 9 = (206060, 5063397) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG71_21_21_8_9 root_projectionUG71_21_21_8_9 cm_projectionUG71_21_21_8_9 rl_projectionUG71_21_21_8_9
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_21_21_8_9_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_21_21_8_9_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_21_21_8_9_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_21_21_8_9_3]
  exact projectionUG71_21_21_8_9_4
private def cML_projectionUG71_21_21_8_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_projectionUG71_21_21_8_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem cMF_projectionUG71_21_21_8_14 : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_projectionUG71_21_21_8_14 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_projectionUG71_21_21_8_14 : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_projectionUG71_21_21_8_14 := by decide +kernel
private theorem rl_projectionUG71_21_21_8_14 : buildRInf 14 126 200 1 = rIL_projectionUG71_21_21_8_14 := by decide +kernel
private theorem projectionUG71_21_21_8_14_0 : pluckerChunk 71 21 21 8 92 14 11 cML_projectionUG71_21_21_8_14 rIL_projectionUG71_21_21_8_14 126 26 87 0 0 = (71746, 1261608) := by decide +kernel
private theorem projectionUG71_21_21_8_14_1 : pluckerChunk 71 21 21 8 92 14 11 cML_projectionUG71_21_21_8_14 rIL_projectionUG71_21_21_8_14 126 26 61 71746 1261608 = (158950, 4140861) := by decide +kernel
private theorem projectionUG71_21_21_8_14_2 : pluckerChunk 71 21 21 8 92 14 11 cML_projectionUG71_21_21_8_14 rIL_projectionUG71_21_21_8_14 126 26 35 158950 4140861 = (171211, 4799608) := by decide +kernel
private theorem projectionUG71_21_21_8_14_3 : pluckerChunk 71 21 21 8 92 14 11 cML_projectionUG71_21_21_8_14 rIL_projectionUG71_21_21_8_14 126 26 9 171211 4799608 = (171211, 4799608) := by decide +kernel
private theorem projectionUG71_21_21_8_14_4 : pluckerChunk 71 21 21 8 92 14 11 cML_projectionUG71_21_21_8_14 rIL_projectionUG71_21_21_8_14 126 9 0 171211 4799608 = (171211, 4799608) := by decide +kernel
theorem projectionUG71_21_21_8_14 : pluckerUGFast 71 21 21 8 92 14 = (171211, 4799608) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG71_21_21_8_14 root_projectionUG71_21_21_8_14 cm_projectionUG71_21_21_8_14 rl_projectionUG71_21_21_8_14
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_21_21_8_14_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_21_21_8_14_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_21_21_8_14_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, projectionUG71_21_21_8_14_3]
  exact projectionUG71_21_21_8_14_4
theorem projectionStats73_21_21_7 : triStatsFast 73 21 21 7 = (7620, 316700, 98476) := by decide +kernel

private theorem projectionRank53_73_21_21_7_0 : triRankChunk 53 21 21 7 70 4 0 = 118009 := by decide +kernel
private theorem projectionRank53_73_21_21_7_1 : triRankChunk 53 21 21 7 4 0 118009 = 119024 := by decide +kernel
theorem projectionRank53_73_21_21_7 : triRankFastB 53 73 21 21 7 = 119024 := by
  apply triRankFastB_of_chunk
  rw [show 73 + 1 = 70 + 4 by decide, triRankChunk_add, Nat.zero_add, projectionRank53_73_21_21_7_0]
  exact projectionRank53_73_21_21_7_1
private def cML_projectionUG73_21_21_7_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_projectionUG73_21_21_7_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112]
private theorem cMF_projectionUG73_21_21_7_2 : cFastB 21 21 7 94 21 21 = 120 := by decide +kernel
private theorem root_projectionUG73_21_21_7_2 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem cm_projectionUG73_21_21_7_2 : buildCMid 21 21 7 94 (nmin (73 + 1) 21) 0 = cML_projectionUG73_21_21_7_2 := by decide +kernel
private theorem rl_projectionUG73_21_21_7_2 : buildRInf 2 120 200 1 = rIL_projectionUG73_21_21_7_2 := by decide +kernel
private theorem projectionUG73_21_21_7_2_0 : pluckerChunk 73 21 21 7 94 2 10 cML_projectionUG73_21_21_7_2 rIL_projectionUG73_21_21_7_2 120 26 89 0 0 = (91398, 494911) := by decide +kernel
private theorem projectionUG73_21_21_7_2_1 : pluckerChunk 73 21 21 7 94 2 10 cML_projectionUG73_21_21_7_2 rIL_projectionUG73_21_21_7_2 120 26 63 91398 494911 = (225178, 3091851) := by decide +kernel
private theorem projectionUG73_21_21_7_2_2 : pluckerChunk 73 21 21 7 94 2 10 cML_projectionUG73_21_21_7_2 rIL_projectionUG73_21_21_7_2 120 26 37 225178 3091851 = (278327, 5394610) := by decide +kernel
private theorem projectionUG73_21_21_7_2_3 : pluckerChunk 73 21 21 7 94 2 10 cML_projectionUG73_21_21_7_2 rIL_projectionUG73_21_21_7_2 120 26 11 278327 5394610 = (280382, 5523928) := by decide +kernel
private theorem projectionUG73_21_21_7_2_4 : pluckerChunk 73 21 21 7 94 2 10 cML_projectionUG73_21_21_7_2 rIL_projectionUG73_21_21_7_2 120 11 0 280382 5523928 = (280382, 5523928) := by decide +kernel
theorem projectionUG73_21_21_7_2 : pluckerUGFast 73 21 21 7 94 2 = (280382, 5523928) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG73_21_21_7_2 root_projectionUG73_21_21_7_2 cm_projectionUG73_21_21_7_2 rl_projectionUG73_21_21_7_2
  rw [show 21 + 94 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, projectionUG73_21_21_7_2_0]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, projectionUG73_21_21_7_2_1]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, projectionUG73_21_21_7_2_2]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, projectionUG73_21_21_7_2_3]
  exact projectionUG73_21_21_7_2_4
private def cML_projectionUG73_21_21_7_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_projectionUG73_21_21_7_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114]
private theorem cMF_projectionUG73_21_21_7_4 : cFastB 21 21 7 94 21 21 = 120 := by decide +kernel
private theorem root_projectionUG73_21_21_7_4 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem cm_projectionUG73_21_21_7_4 : buildCMid 21 21 7 94 (nmin (73 + 1) 21) 0 = cML_projectionUG73_21_21_7_4 := by decide +kernel
private theorem rl_projectionUG73_21_21_7_4 : buildRInf 4 120 200 1 = rIL_projectionUG73_21_21_7_4 := by decide +kernel
private theorem projectionUG73_21_21_7_4_0 : pluckerChunk 73 21 21 7 94 4 10 cML_projectionUG73_21_21_7_4 rIL_projectionUG73_21_21_7_4 120 26 89 0 0 = (88156, 663816) := by decide +kernel
private theorem projectionUG73_21_21_7_4_1 : pluckerChunk 73 21 21 7 94 4 10 cML_projectionUG73_21_21_7_4 rIL_projectionUG73_21_21_7_4 120 26 63 88156 663816 = (211547, 3458496) := by decide +kernel
private theorem projectionUG73_21_21_7_4_2 : pluckerChunk 73 21 21 7 94 4 10 cML_projectionUG73_21_21_7_4 rIL_projectionUG73_21_21_7_4 120 26 37 211547 3458496 = (254270, 5433365) := by decide +kernel
private theorem projectionUG73_21_21_7_4_3 : pluckerChunk 73 21 21 7 94 4 10 cML_projectionUG73_21_21_7_4 rIL_projectionUG73_21_21_7_4 120 26 11 254270 5433365 = (254792, 5468006) := by decide +kernel
private theorem projectionUG73_21_21_7_4_4 : pluckerChunk 73 21 21 7 94 4 10 cML_projectionUG73_21_21_7_4 rIL_projectionUG73_21_21_7_4 120 11 0 254792 5468006 = (254792, 5468006) := by decide +kernel
theorem projectionUG73_21_21_7_4 : pluckerUGFast 73 21 21 7 94 4 = (254792, 5468006) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG73_21_21_7_4 root_projectionUG73_21_21_7_4 cm_projectionUG73_21_21_7_4 rl_projectionUG73_21_21_7_4
  rw [show 21 + 94 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, projectionUG73_21_21_7_4_0]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, projectionUG73_21_21_7_4_1]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, projectionUG73_21_21_7_4_2]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, projectionUG73_21_21_7_4_3]
  exact projectionUG73_21_21_7_4_4
theorem projectionStats74_22_22_8 : triStatsFast 74 22 22 8 = (8640, 365490, 118500) := by decide +kernel

private theorem projectionRank54_74_22_22_8_0 : triRankChunk 54 22 22 8 70 5 0 = 135734 := by decide +kernel
private theorem projectionRank54_74_22_22_8_1 : triRankChunk 54 22 22 8 5 0 135734 = 137519 := by decide +kernel
theorem projectionRank54_74_22_22_8 : triRankFastB 54 74 22 22 8 = 137519 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, projectionRank54_74_22_22_8_0]
  exact projectionRank54_74_22_22_8_1
private def cML_projectionUG74_22_22_8_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_projectionUG74_22_22_8_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_projectionUG74_22_22_8_2 : cFastB 22 22 8 96 22 22 = 135 := by decide +kernel
private theorem root_projectionUG74_22_22_8_2 : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_projectionUG74_22_22_8_2 : buildCMid 22 22 8 96 (nmin (74 + 1) 22) 0 = cML_projectionUG74_22_22_8_2 := by decide +kernel
private theorem rl_projectionUG74_22_22_8_2 : buildRInf 2 135 200 1 = rIL_projectionUG74_22_22_8_2 := by decide +kernel
private theorem projectionUG74_22_22_8_2_0 : pluckerChunk 74 22 22 8 96 2 11 cML_projectionUG74_22_22_8_2 rIL_projectionUG74_22_22_8_2 135 26 92 0 0 = (97838, 508054) := by decide +kernel
private theorem projectionUG74_22_22_8_2_1 : pluckerChunk 74 22 22 8 96 2 11 cML_projectionUG74_22_22_8_2 rIL_projectionUG74_22_22_8_2 135 26 66 97838 508054 = (254386, 3366968) := by decide +kernel
private theorem projectionUG74_22_22_8_2_2 : pluckerChunk 74 22 22 8 96 2 11 cML_projectionUG74_22_22_8_2 rIL_projectionUG74_22_22_8_2 135 26 40 254386 3366968 = (320463, 6159209) := by decide +kernel
private theorem projectionUG74_22_22_8_2_3 : pluckerChunk 74 22 22 8 96 2 11 cML_projectionUG74_22_22_8_2 rIL_projectionUG74_22_22_8_2 135 26 14 320463 6159209 = (324250, 6393766) := by decide +kernel
private theorem projectionUG74_22_22_8_2_4 : pluckerChunk 74 22 22 8 96 2 11 cML_projectionUG74_22_22_8_2 rIL_projectionUG74_22_22_8_2 135 14 0 324250 6393766 = (324250, 6393766) := by decide +kernel
theorem projectionUG74_22_22_8_2 : pluckerUGFast 74 22 22 8 96 2 = (324250, 6393766) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG74_22_22_8_2 root_projectionUG74_22_22_8_2 cm_projectionUG74_22_22_8_2 rl_projectionUG74_22_22_8_2
  rw [show 22 + 96 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_8_2_0]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_8_2_1]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_8_2_2]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_8_2_3]
  exact projectionUG74_22_22_8_2_4
private def cML_projectionUG74_22_22_8_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_projectionUG74_22_22_8_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126]
private theorem cMF_projectionUG74_22_22_8_4 : cFastB 22 22 8 96 22 22 = 135 := by decide +kernel
private theorem root_projectionUG74_22_22_8_4 : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_projectionUG74_22_22_8_4 : buildCMid 22 22 8 96 (nmin (74 + 1) 22) 0 = cML_projectionUG74_22_22_8_4 := by decide +kernel
private theorem rl_projectionUG74_22_22_8_4 : buildRInf 4 135 200 1 = rIL_projectionUG74_22_22_8_4 := by decide +kernel
private theorem projectionUG74_22_22_8_4_0 : pluckerChunk 74 22 22 8 96 4 11 cML_projectionUG74_22_22_8_4 rIL_projectionUG74_22_22_8_4 135 26 92 0 0 = (94493, 686993) := by decide +kernel
private theorem projectionUG74_22_22_8_4_1 : pluckerChunk 74 22 22 8 96 4 11 cML_projectionUG74_22_22_8_4 rIL_projectionUG74_22_22_8_4 135 26 66 94493 686993 = (239262, 3801230) := by decide +kernel
private theorem projectionUG74_22_22_8_4_2 : pluckerChunk 74 22 22 8 96 4 11 cML_projectionUG74_22_22_8_4 rIL_projectionUG74_22_22_8_4 135 26 40 239262 3801230 = (293190, 6246025) := by decide +kernel
private theorem projectionUG74_22_22_8_4_3 : pluckerChunk 74 22 22 8 96 4 11 cML_projectionUG74_22_22_8_4 rIL_projectionUG74_22_22_8_4 135 26 14 293190 6246025 = (294476, 6329942) := by decide +kernel
private theorem projectionUG74_22_22_8_4_4 : pluckerChunk 74 22 22 8 96 4 11 cML_projectionUG74_22_22_8_4 rIL_projectionUG74_22_22_8_4 135 14 0 294476 6329942 = (294476, 6329942) := by decide +kernel
theorem projectionUG74_22_22_8_4 : pluckerUGFast 74 22 22 8 96 4 = (294476, 6329942) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG74_22_22_8_4 root_projectionUG74_22_22_8_4 cm_projectionUG74_22_22_8_4 rl_projectionUG74_22_22_8_4
  rw [show 22 + 96 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_8_4_0]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_8_4_1]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_8_4_2]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_8_4_3]
  exact projectionUG74_22_22_8_4_4
private def cML_projectionUG74_22_22_8_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_projectionUG74_22_22_8_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133]
private theorem cMF_projectionUG74_22_22_8_6 : cFastB 22 22 8 96 22 22 = 135 := by decide +kernel
private theorem root_projectionUG74_22_22_8_6 : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_projectionUG74_22_22_8_6 : buildCMid 22 22 8 96 (nmin (74 + 1) 22) 0 = cML_projectionUG74_22_22_8_6 := by decide +kernel
private theorem rl_projectionUG74_22_22_8_6 : buildRInf 6 135 200 1 = rIL_projectionUG74_22_22_8_6 := by decide +kernel
private theorem projectionUG74_22_22_8_6_0 : pluckerChunk 74 22 22 8 96 6 11 cML_projectionUG74_22_22_8_6 rIL_projectionUG74_22_22_8_6 135 26 92 0 0 = (91189, 850229) := by decide +kernel
private theorem projectionUG74_22_22_8_6_1 : pluckerChunk 74 22 22 8 96 6 11 cML_projectionUG74_22_22_8_6 rIL_projectionUG74_22_22_8_6 135 26 66 91189 850229 = (226250, 4120871) := by decide +kernel
private theorem projectionUG74_22_22_8_6_2 : pluckerChunk 74 22 22 8 96 6 11 cML_projectionUG74_22_22_8_6 rIL_projectionUG74_22_22_8_6 135 26 40 226250 4120871 = (270693, 6238827) := by decide +kernel
private theorem projectionUG74_22_22_8_6_3 : pluckerChunk 74 22 22 8 96 6 11 cML_projectionUG74_22_22_8_6 rIL_projectionUG74_22_22_8_6 135 26 14 270693 6238827 = (270992, 6259276) := by decide +kernel
private theorem projectionUG74_22_22_8_6_4 : pluckerChunk 74 22 22 8 96 6 11 cML_projectionUG74_22_22_8_6 rIL_projectionUG74_22_22_8_6 135 14 0 270992 6259276 = (270992, 6259276) := by decide +kernel
theorem projectionUG74_22_22_8_6 : pluckerUGFast 74 22 22 8 96 6 = (270992, 6259276) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG74_22_22_8_6 root_projectionUG74_22_22_8_6 cm_projectionUG74_22_22_8_6 rl_projectionUG74_22_22_8_6
  rw [show 22 + 96 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_8_6_0]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_8_6_1]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_8_6_2]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_8_6_3]
  exact projectionUG74_22_22_8_6_4
private def cML_projectionUG74_22_22_8_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_projectionUG74_22_22_8_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem cMF_projectionUG74_22_22_8_7 : cFastB 22 22 8 96 22 22 = 135 := by decide +kernel
private theorem root_projectionUG74_22_22_8_7 : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_projectionUG74_22_22_8_7 : buildCMid 22 22 8 96 (nmin (74 + 1) 22) 0 = cML_projectionUG74_22_22_8_7 := by decide +kernel
private theorem rl_projectionUG74_22_22_8_7 : buildRInf 7 135 200 1 = rIL_projectionUG74_22_22_8_7 := by decide +kernel
private theorem projectionUG74_22_22_8_7_0 : pluckerChunk 74 22 22 8 96 7 11 cML_projectionUG74_22_22_8_7 rIL_projectionUG74_22_22_8_7 135 26 92 0 0 = (89546, 926409) := by decide +kernel
private theorem projectionUG74_22_22_8_7_1 : pluckerChunk 74 22 22 8 96 7 11 cML_projectionUG74_22_22_8_7 rIL_projectionUG74_22_22_8_7 135 26 66 89546 926409 = (220334, 4248665) := by decide +kernel
private theorem projectionUG74_22_22_8_7_2 : pluckerChunk 74 22 22 8 96 7 11 cML_projectionUG74_22_22_8_7 rIL_projectionUG74_22_22_8_7 135 26 40 220334 4248665 = (260777, 6214154) := by decide +kernel
private theorem projectionUG74_22_22_8_7_3 : pluckerChunk 74 22 22 8 96 7 11 cML_projectionUG74_22_22_8_7 rIL_projectionUG74_22_22_8_7 135 26 14 260777 6214154 = (260887, 6221850) := by decide +kernel
private theorem projectionUG74_22_22_8_7_4 : pluckerChunk 74 22 22 8 96 7 11 cML_projectionUG74_22_22_8_7 rIL_projectionUG74_22_22_8_7 135 14 0 260887 6221850 = (260887, 6221850) := by decide +kernel
theorem projectionUG74_22_22_8_7 : pluckerUGFast 74 22 22 8 96 7 = (260887, 6221850) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG74_22_22_8_7 root_projectionUG74_22_22_8_7 cm_projectionUG74_22_22_8_7 rl_projectionUG74_22_22_8_7
  rw [show 22 + 96 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_8_7_0]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_8_7_1]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_8_7_2]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_8_7_3]
  exact projectionUG74_22_22_8_7_4

end Koala7000.MiddleBanks
