import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part16
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats101_29_29_12 : triStatsFast 101 29 29 12 = (20475, 1177644, 378313) := by decide +kernel

private theorem projectionRank74_101_29_29_12_0 : triRankChunk 74 29 29 12 70 32 0 = 234636 := by decide +kernel
private theorem projectionRank74_101_29_29_12_1 : triRankChunk 74 29 29 12 32 0 234636 = 449292 := by decide +kernel
theorem projectionRank74_101_29_29_12 : triRankFastB 74 101 29 29 12 = 449292 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, projectionRank74_101_29_29_12_0]
  exact projectionRank74_101_29_29_12_1
private def cML_projectionUG101_29_29_12_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_projectionUG101_29_29_12_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222]
private theorem cMF_projectionUG101_29_29_12_7 : cFastB 29 29 12 130 29 29 = 234 := by decide +kernel
private theorem root_projectionUG101_29_29_12_7 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_projectionUG101_29_29_12_7 : buildCMid 29 29 12 130 (nmin (101 + 1) 29) 0 = cML_projectionUG101_29_29_12_7 := by decide +kernel
private theorem rl_projectionUG101_29_29_12_7 : buildRInf 7 234 200 1 = rIL_projectionUG101_29_29_12_7 := by decide +kernel
private theorem projectionUG101_29_29_12_7_0 : pluckerChunk 101 29 29 12 130 7 15 cML_projectionUG101_29_29_12_7 rIL_projectionUG101_29_29_12_7 234 26 133 0 0 = (143283, 1410996) := by decide +kernel
private theorem projectionUG101_29_29_12_7_1 : pluckerChunk 101 29 29 12 130 7 15 cML_projectionUG101_29_29_12_7 rIL_projectionUG101_29_29_12_7 234 26 107 143283 1410996 = (547860, 9361027) := by decide +kernel
private theorem projectionUG101_29_29_12_7_2 : pluckerChunk 101 29 29 12 130 7 15 cML_projectionUG101_29_29_12_7 rIL_projectionUG101_29_29_12_7 234 26 81 547860 9361027 = (802452, 20686926) := by decide +kernel
private theorem projectionUG101_29_29_12_7_3 : pluckerChunk 101 29 29 12 130 7 15 cML_projectionUG101_29_29_12_7 rIL_projectionUG101_29_29_12_7 234 26 55 802452 20686926 = (899484, 27347762) := by decide +kernel
private theorem projectionUG101_29_29_12_7_4 : pluckerChunk 101 29 29 12 130 7 15 cML_projectionUG101_29_29_12_7 rIL_projectionUG101_29_29_12_7 234 26 29 899484 27347762 = (902819, 27645847) := by decide +kernel
private theorem projectionUG101_29_29_12_7_5 : pluckerChunk 101 29 29 12 130 7 15 cML_projectionUG101_29_29_12_7 rIL_projectionUG101_29_29_12_7 234 26 3 902819 27645847 = (902819, 27645847) := by decide +kernel
private theorem projectionUG101_29_29_12_7_6 : pluckerChunk 101 29 29 12 130 7 15 cML_projectionUG101_29_29_12_7 rIL_projectionUG101_29_29_12_7 234 3 0 902819 27645847 = (902819, 27645847) := by decide +kernel
theorem projectionUG101_29_29_12_7 : pluckerUGFast 101 29 29 12 130 7 = (902819, 27645847) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG101_29_29_12_7 root_projectionUG101_29_29_12_7 cm_projectionUG101_29_29_12_7 rl_projectionUG101_29_29_12_7
  rw [show 29 + 130 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, projectionUG101_29_29_12_7_0]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, projectionUG101_29_29_12_7_1]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG101_29_29_12_7_2]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG101_29_29_12_7_3]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG101_29_29_12_7_4]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG101_29_29_12_7_5]
  exact projectionUG101_29_29_12_7_6
private def cML_projectionUG101_29_29_12_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_projectionUG101_29_29_12_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226]
private theorem cMF_projectionUG101_29_29_12_9 : cFastB 29 29 12 130 29 29 = 234 := by decide +kernel
private theorem root_projectionUG101_29_29_12_9 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_projectionUG101_29_29_12_9 : buildCMid 29 29 12 130 (nmin (101 + 1) 29) 0 = cML_projectionUG101_29_29_12_9 := by decide +kernel
private theorem rl_projectionUG101_29_29_12_9 : buildRInf 9 234 200 1 = rIL_projectionUG101_29_29_12_9 := by decide +kernel
private theorem projectionUG101_29_29_12_9_0 : pluckerChunk 101 29 29 12 130 9 15 cML_projectionUG101_29_29_12_9 rIL_projectionUG101_29_29_12_9 234 26 133 0 0 = (139825, 1656710) := by decide +kernel
private theorem projectionUG101_29_29_12_9_1 : pluckerChunk 101 29 29 12 130 9 15 cML_projectionUG101_29_29_12_9 rIL_projectionUG101_29_29_12_9 234 26 107 139825 1656710 = (529955, 10245412) := by decide +kernel
private theorem projectionUG101_29_29_12_9_2 : pluckerChunk 101 29 29 12 130 9 15 cML_projectionUG101_29_29_12_9 rIL_projectionUG101_29_29_12_9 234 26 81 529955 10245412 = (768921, 21484029) := by decide +kernel
private theorem projectionUG101_29_29_12_9_3 : pluckerChunk 101 29 29 12 130 9 15 cML_projectionUG101_29_29_12_9 rIL_projectionUG101_29_29_12_9 234 26 55 768921 21484029 = (850998, 27301013) := by decide +kernel
private theorem projectionUG101_29_29_12_9_4 : pluckerChunk 101 29 29 12 130 9 15 cML_projectionUG101_29_29_12_9 rIL_projectionUG101_29_29_12_9 234 26 29 850998 27301013 = (852240, 27415568) := by decide +kernel
private theorem projectionUG101_29_29_12_9_5 : pluckerChunk 101 29 29 12 130 9 15 cML_projectionUG101_29_29_12_9 rIL_projectionUG101_29_29_12_9 234 26 3 852240 27415568 = (852240, 27415568) := by decide +kernel
private theorem projectionUG101_29_29_12_9_6 : pluckerChunk 101 29 29 12 130 9 15 cML_projectionUG101_29_29_12_9 rIL_projectionUG101_29_29_12_9 234 3 0 852240 27415568 = (852240, 27415568) := by decide +kernel
theorem projectionUG101_29_29_12_9 : pluckerUGFast 101 29 29 12 130 9 = (852240, 27415568) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG101_29_29_12_9 root_projectionUG101_29_29_12_9 cm_projectionUG101_29_29_12_9 rl_projectionUG101_29_29_12_9
  rw [show 29 + 130 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, projectionUG101_29_29_12_9_0]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, projectionUG101_29_29_12_9_1]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG101_29_29_12_9_2]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG101_29_29_12_9_3]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG101_29_29_12_9_4]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG101_29_29_12_9_5]
  exact projectionUG101_29_29_12_9_6
private def cML_projectionUG101_29_29_12_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_projectionUG101_29_29_12_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215]
private theorem cMF_projectionUG101_29_29_12_10 : cFastB 29 29 12 130 29 29 = 234 := by decide +kernel
private theorem root_projectionUG101_29_29_12_10 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_projectionUG101_29_29_12_10 : buildCMid 29 29 12 130 (nmin (101 + 1) 29) 0 = cML_projectionUG101_29_29_12_10 := by decide +kernel
private theorem rl_projectionUG101_29_29_12_10 : buildRInf 10 234 200 1 = rIL_projectionUG101_29_29_12_10 := by decide +kernel
private theorem projectionUG101_29_29_12_10_0 : pluckerChunk 101 29 29 12 130 10 15 cML_projectionUG101_29_29_12_10 rIL_projectionUG101_29_29_12_10 234 26 133 0 0 = (138096, 1774380) := by decide +kernel
private theorem projectionUG101_29_29_12_10_1 : pluckerChunk 101 29 29 12 130 10 15 cML_projectionUG101_29_29_12_10 rIL_projectionUG101_29_29_12_10 234 26 107 138096 1774380 = (521384, 10643272) := by decide +kernel
private theorem projectionUG101_29_29_12_10_2 : pluckerChunk 101 29 29 12 130 10 15 cML_projectionUG101_29_29_12_10 rIL_projectionUG101_29_29_12_10 234 26 81 521384 10643272 = (753122, 21813691) := by decide +kernel
private theorem projectionUG101_29_29_12_10_3 : pluckerChunk 101 29 29 12 130 10 15 cML_projectionUG101_29_29_12_10 rIL_projectionUG101_29_29_12_10 234 26 55 753122 21813691 = (828460, 27227904) := by decide +kernel
private theorem projectionUG101_29_29_12_10_4 : pluckerChunk 101 29 29 12 130 10 15 cML_projectionUG101_29_29_12_10 rIL_projectionUG101_29_29_12_10 234 26 29 828460 27227904 = (829121, 27289844) := by decide +kernel
private theorem projectionUG101_29_29_12_10_5 : pluckerChunk 101 29 29 12 130 10 15 cML_projectionUG101_29_29_12_10 rIL_projectionUG101_29_29_12_10 234 26 3 829121 27289844 = (829121, 27289844) := by decide +kernel
private theorem projectionUG101_29_29_12_10_6 : pluckerChunk 101 29 29 12 130 10 15 cML_projectionUG101_29_29_12_10 rIL_projectionUG101_29_29_12_10 234 3 0 829121 27289844 = (829121, 27289844) := by decide +kernel
theorem projectionUG101_29_29_12_10 : pluckerUGFast 101 29 29 12 130 10 = (829121, 27289844) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG101_29_29_12_10 root_projectionUG101_29_29_12_10 cm_projectionUG101_29_29_12_10 rl_projectionUG101_29_29_12_10
  rw [show 29 + 130 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, projectionUG101_29_29_12_10_0]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, projectionUG101_29_29_12_10_1]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG101_29_29_12_10_2]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG101_29_29_12_10_3]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG101_29_29_12_10_4]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG101_29_29_12_10_5]
  exact projectionUG101_29_29_12_10_6
theorem projectionStats103_34_34_15 : triStatsFast 103 34 34 15 = (27840, 1661680, 605480) := by decide +kernel

private theorem projectionRank76_103_34_34_15_0 : triRankChunk 76 34 34 15 70 34 0 = 331934 := by decide +kernel
private theorem projectionRank76_103_34_34_15_1 : triRankChunk 76 34 34 15 34 0 331934 = 618094 := by decide +kernel
theorem projectionRank76_103_34_34_15 : triRankFastB 76 103 34 34 15 = 618094 := by
  apply triRankFastB_of_chunk
  rw [show 103 + 1 = 70 + 34 by decide, triRankChunk_add, Nat.zero_add, projectionRank76_103_34_34_15_0]
  exact projectionRank76_103_34_34_15_1
private def cML_projectionUG103_34_34_15_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_projectionUG103_34_34_15_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306]
private theorem cMF_projectionUG103_34_34_15_0 : cFastB 34 34 15 137 34 34 = 320 := by decide +kernel
private theorem root_projectionUG103_34_34_15_0 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem cm_projectionUG103_34_34_15_0 : buildCMid 34 34 15 137 (nmin (103 + 1) 34) 0 = cML_projectionUG103_34_34_15_0 := by decide +kernel
private theorem rl_projectionUG103_34_34_15_0 : buildRInf 0 320 200 1 = rIL_projectionUG103_34_34_15_0 := by decide +kernel
private theorem projectionUG103_34_34_15_0_0 : pluckerChunk 103 34 34 15 137 0 17 cML_projectionUG103_34_34_15_0 rIL_projectionUG103_34_34_15_0 320 26 145 0 0 = (158844, 451800) := by decide +kernel
private theorem projectionUG103_34_34_15_0_1 : pluckerChunk 103 34 34 15 137 0 17 cML_projectionUG103_34_34_15_0 rIL_projectionUG103_34_34_15_0 320 26 119 158844 451800 = (778834, 5106314) := by decide +kernel
private theorem projectionUG103_34_34_15_0_2 : pluckerChunk 103 34 34 15 137 0 17 cML_projectionUG103_34_34_15_0 rIL_projectionUG103_34_34_15_0 320 26 93 778834 5106314 = (1283521, 17907155) := by decide +kernel
private theorem projectionUG103_34_34_15_0_3 : pluckerChunk 103 34 34 15 137 0 17 cML_projectionUG103_34_34_15_0 rIL_projectionUG103_34_34_15_0 320 26 67 1283521 17907155 = (1573603, 32492661) := by decide +kernel
private theorem projectionUG103_34_34_15_0_4 : pluckerChunk 103 34 34 15 137 0 17 cML_projectionUG103_34_34_15_0 rIL_projectionUG103_34_34_15_0 320 26 41 1573603 32492661 = (1660105, 38834693) := by decide +kernel
private theorem projectionUG103_34_34_15_0_5 : pluckerChunk 103 34 34 15 137 0 17 cML_projectionUG103_34_34_15_0 rIL_projectionUG103_34_34_15_0 320 26 15 1660105 38834693 = (1661425, 38958901) := by decide +kernel
private theorem projectionUG103_34_34_15_0_6 : pluckerChunk 103 34 34 15 137 0 17 cML_projectionUG103_34_34_15_0 rIL_projectionUG103_34_34_15_0 320 15 0 1661425 38958901 = (1661425, 38958901) := by decide +kernel
theorem projectionUG103_34_34_15_0 : pluckerUGFast 103 34 34 15 137 0 = (1661425, 38958901) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG103_34_34_15_0 root_projectionUG103_34_34_15_0 cm_projectionUG103_34_34_15_0 rl_projectionUG103_34_34_15_0
  rw [show 34 + 137 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, projectionUG103_34_34_15_0_0]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, projectionUG103_34_34_15_0_1]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, projectionUG103_34_34_15_0_2]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG103_34_34_15_0_3]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG103_34_34_15_0_4]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG103_34_34_15_0_5]
  exact projectionUG103_34_34_15_0_6
private def cML_projectionUG103_34_34_15_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_projectionUG103_34_34_15_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308]
private theorem cMF_projectionUG103_34_34_15_11 : cFastB 34 34 15 137 34 34 = 320 := by decide +kernel
private theorem root_projectionUG103_34_34_15_11 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem cm_projectionUG103_34_34_15_11 : buildCMid 34 34 15 137 (nmin (103 + 1) 34) 0 = cML_projectionUG103_34_34_15_11 := by decide +kernel
private theorem rl_projectionUG103_34_34_15_11 : buildRInf 11 320 200 1 = rIL_projectionUG103_34_34_15_11 := by decide +kernel
private theorem projectionUG103_34_34_15_11_0 : pluckerChunk 103 34 34 15 137 11 17 cML_projectionUG103_34_34_15_11 rIL_projectionUG103_34_34_15_11 320 26 145 0 0 = (139825, 1936360) := by decide +kernel
private theorem projectionUG103_34_34_15_11_1 : pluckerChunk 103 34 34 15 137 11 17 cML_projectionUG103_34_34_15_11 rIL_projectionUG103_34_34_15_11 320 26 119 139825 1936360 = (651260, 12766188) := by decide +kernel
private theorem projectionUG103_34_34_15_11_2 : pluckerChunk 103 34 34 15 137 11 17 cML_projectionUG103_34_34_15_11 rIL_projectionUG103_34_34_15_11 320 26 93 651260 12766188 = (994746, 28105694) := by decide +kernel
private theorem projectionUG103_34_34_15_11_3 : pluckerChunk 103 34 34 15 137 11 17 cML_projectionUG103_34_34_15_11 rIL_projectionUG103_34_34_15_11 320 26 67 994746 28105694 = (1123208, 36963837) := by decide +kernel
private theorem projectionUG103_34_34_15_11_4 : pluckerChunk 103 34 34 15 137 11 17 cML_projectionUG103_34_34_15_11 rIL_projectionUG103_34_34_15_11 320 26 41 1123208 36963837 = (1127368, 37340457) := by decide +kernel
private theorem projectionUG103_34_34_15_11_5 : pluckerChunk 103 34 34 15 137 11 17 cML_projectionUG103_34_34_15_11 rIL_projectionUG103_34_34_15_11 320 26 15 1127368 37340457 = (1127368, 37340457) := by decide +kernel
private theorem projectionUG103_34_34_15_11_6 : pluckerChunk 103 34 34 15 137 11 17 cML_projectionUG103_34_34_15_11 rIL_projectionUG103_34_34_15_11 320 15 0 1127368 37340457 = (1127368, 37340457) := by decide +kernel
theorem projectionUG103_34_34_15_11 : pluckerUGFast 103 34 34 15 137 11 = (1127368, 37340457) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG103_34_34_15_11 root_projectionUG103_34_34_15_11 cm_projectionUG103_34_34_15_11 rl_projectionUG103_34_34_15_11
  rw [show 34 + 137 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, projectionUG103_34_34_15_11_0]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, projectionUG103_34_34_15_11_1]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, projectionUG103_34_34_15_11_2]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG103_34_34_15_11_3]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG103_34_34_15_11_4]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG103_34_34_15_11_5]
  exact projectionUG103_34_34_15_11_6
theorem projectionStats106_28_28_11 : triStatsFast 106 28 28 11 = (20088, 1201086, 356730) := by decide +kernel

private theorem projectionRank77_106_28_28_11_0 : triRankChunk 77 28 28 11 70 37 0 = 197328 := by decide +kernel
private theorem projectionRank77_106_28_28_11_1 : triRankChunk 77 28 28 11 37 0 197328 = 459858 := by decide +kernel
theorem projectionRank77_106_28_28_11 : triRankFastB 77 106 28 28 11 = 459858 := by
  apply triRankFastB_of_chunk
  rw [show 106 + 1 = 70 + 37 by decide, triRankChunk_add, Nat.zero_add, projectionRank77_106_28_28_11_0]
  exact projectionRank77_106_28_28_11_1
private def cML_projectionUG106_28_28_11_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_projectionUG106_28_28_11_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207]
private theorem cMF_projectionUG106_28_28_11_9 : cFastB 28 28 11 134 28 28 = 216 := by decide +kernel
private theorem root_projectionUG106_28_28_11_9 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_projectionUG106_28_28_11_9 : buildCMid 28 28 11 134 (nmin (106 + 1) 28) 0 = cML_projectionUG106_28_28_11_9 := by decide +kernel
private theorem rl_projectionUG106_28_28_11_9 : buildRInf 9 216 200 1 = rIL_projectionUG106_28_28_11_9 := by decide +kernel
private theorem projectionUG106_28_28_11_9_0 : pluckerChunk 106 28 28 11 134 9 14 cML_projectionUG106_28_28_11_9 rIL_projectionUG106_28_28_11_9 216 26 136 0 0 = (148203, 1757257) := by decide +kernel
private theorem projectionUG106_28_28_11_9_1 : pluckerChunk 106 28 28 11 134 9 14 cML_projectionUG106_28_28_11_9 rIL_projectionUG106_28_28_11_9 216 26 110 148203 1757257 = (536256, 10638879) := by decide +kernel
private theorem projectionUG106_28_28_11_9_2 : pluckerChunk 106 28 28 11 134 9 14 cML_projectionUG106_28_28_11_9 rIL_projectionUG106_28_28_11_9 216 26 84 536256 10638879 = (781800, 22476237) := by decide +kernel
private theorem projectionUG106_28_28_11_9_3 : pluckerChunk 106 28 28 11 134 9 14 cML_projectionUG106_28_28_11_9 rIL_projectionUG106_28_28_11_9 216 26 58 781800 22476237 = (881478, 29718296) := by decide +kernel
private theorem projectionUG106_28_28_11_9_4 : pluckerChunk 106 28 28 11 134 9 14 cML_projectionUG106_28_28_11_9 rIL_projectionUG106_28_28_11_9 216 26 32 881478 29718296 = (885831, 30125008) := by decide +kernel
private theorem projectionUG106_28_28_11_9_5 : pluckerChunk 106 28 28 11 134 9 14 cML_projectionUG106_28_28_11_9 rIL_projectionUG106_28_28_11_9 216 26 6 885831 30125008 = (885831, 30125008) := by decide +kernel
private theorem projectionUG106_28_28_11_9_6 : pluckerChunk 106 28 28 11 134 9 14 cML_projectionUG106_28_28_11_9 rIL_projectionUG106_28_28_11_9 216 6 0 885831 30125008 = (885831, 30125008) := by decide +kernel
theorem projectionUG106_28_28_11_9 : pluckerUGFast 106 28 28 11 134 9 = (885831, 30125008) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG106_28_28_11_9 root_projectionUG106_28_28_11_9 cm_projectionUG106_28_28_11_9 rl_projectionUG106_28_28_11_9
  rw [show 28 + 134 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, projectionUG106_28_28_11_9_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, projectionUG106_28_28_11_9_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, projectionUG106_28_28_11_9_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, projectionUG106_28_28_11_9_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, projectionUG106_28_28_11_9_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, projectionUG106_28_28_11_9_5]
  exact projectionUG106_28_28_11_9_6
private def cML_projectionUG106_28_28_11_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_projectionUG106_28_28_11_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211]
private theorem cMF_projectionUG106_28_28_11_13 : cFastB 28 28 11 134 28 28 = 216 := by decide +kernel
private theorem root_projectionUG106_28_28_11_13 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_projectionUG106_28_28_11_13 : buildCMid 28 28 11 134 (nmin (106 + 1) 28) 0 = cML_projectionUG106_28_28_11_13 := by decide +kernel
private theorem rl_projectionUG106_28_28_11_13 : buildRInf 13 216 200 1 = rIL_projectionUG106_28_28_11_13 := by decide +kernel
private theorem projectionUG106_28_28_11_13_0 : pluckerChunk 106 28 28 11 134 13 14 cML_projectionUG106_28_28_11_13 rIL_projectionUG106_28_28_11_13 216 26 136 0 0 = (141299, 2240817) := by decide +kernel
private theorem projectionUG106_28_28_11_13_1 : pluckerChunk 106 28 28 11 134 13 14 cML_projectionUG106_28_28_11_13 rIL_projectionUG106_28_28_11_13 216 26 110 141299 2240817 = (505286, 12125789) := by decide +kernel
private theorem projectionUG106_28_28_11_13_2 : pluckerChunk 106 28 28 11 134 13 14 cML_projectionUG106_28_28_11_13 rIL_projectionUG106_28_28_11_13 216 26 84 505286 12125789 = (726208, 23727405) := by decide +kernel
private theorem projectionUG106_28_28_11_13_3 : pluckerChunk 106 28 28 11 134 13 14 cML_projectionUG106_28_28_11_13 rIL_projectionUG106_28_28_11_13 216 26 58 726208 23727405 = (802029, 29519797) := by decide +kernel
private theorem projectionUG106_28_28_11_13_4 : pluckerChunk 106 28 28 11 134 13 14 cML_projectionUG106_28_28_11_13 rIL_projectionUG106_28_28_11_13 216 26 32 802029 29519797 = (802879, 29603184) := by decide +kernel
private theorem projectionUG106_28_28_11_13_5 : pluckerChunk 106 28 28 11 134 13 14 cML_projectionUG106_28_28_11_13 rIL_projectionUG106_28_28_11_13 216 26 6 802879 29603184 = (802879, 29603184) := by decide +kernel
private theorem projectionUG106_28_28_11_13_6 : pluckerChunk 106 28 28 11 134 13 14 cML_projectionUG106_28_28_11_13 rIL_projectionUG106_28_28_11_13 216 6 0 802879 29603184 = (802879, 29603184) := by decide +kernel
theorem projectionUG106_28_28_11_13 : pluckerUGFast 106 28 28 11 134 13 = (802879, 29603184) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG106_28_28_11_13 root_projectionUG106_28_28_11_13 cm_projectionUG106_28_28_11_13 rl_projectionUG106_28_28_11_13
  rw [show 28 + 134 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, projectionUG106_28_28_11_13_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, projectionUG106_28_28_11_13_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, projectionUG106_28_28_11_13_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, projectionUG106_28_28_11_13_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, projectionUG106_28_28_11_13_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, projectionUG106_28_28_11_13_5]
  exact projectionUG106_28_28_11_13_6
theorem projectionStats108_32_32_12 : triStatsFast 108 32 32 12 = (25389, 1567202, 510874) := by decide +kernel

private theorem projectionRank79_108_32_32_12_0 : triRankChunk 79 32 32 12 70 39 0 = 256798 := by decide +kernel
private theorem projectionRank79_108_32_32_12_1 : triRankChunk 79 32 32 12 39 0 256798 = 590222 := by decide +kernel
theorem projectionRank79_108_32_32_12 : triRankFastB 79 108 32 32 12 = 590222 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, projectionRank79_108_32_32_12_0]
  exact projectionRank79_108_32_32_12_1
private def cML_projectionUG108_32_32_12_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 207, 218, 228, 237, 245, 252, 258, 263, 267, 270, 272]
private def rIL_projectionUG108_32_32_12_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255]
private theorem cMF_projectionUG108_32_32_12_10 : cFastB 32 32 12 140 32 32 = 273 := by decide +kernel
private theorem root_projectionUG108_32_32_12_10 : Nat.sqrt 273 = 16 := by decide +kernel
private theorem cm_projectionUG108_32_32_12_10 : buildCMid 32 32 12 140 (nmin (108 + 1) 32) 0 = cML_projectionUG108_32_32_12_10 := by decide +kernel
private theorem rl_projectionUG108_32_32_12_10 : buildRInf 10 273 200 1 = rIL_projectionUG108_32_32_12_10 := by decide +kernel
private theorem projectionUG108_32_32_12_10_0 : pluckerChunk 108 32 32 12 140 10 16 cML_projectionUG108_32_32_12_10 rIL_projectionUG108_32_32_12_10 273 26 146 0 0 = (150199, 1929465) := by decide +kernel
private theorem projectionUG108_32_32_12_10_1 : pluckerChunk 108 32 32 12 140 10 16 cML_projectionUG108_32_32_12_10 rIL_projectionUG108_32_32_12_10 273 26 120 150199 1929465 = (637653, 12399195) := by decide +kernel
private theorem projectionUG108_32_32_12_10_2 : pluckerChunk 108 32 32 12 140 10 16 cML_projectionUG108_32_32_12_10 rIL_projectionUG108_32_32_12_10 273 26 94 637653 12399195 = (965656, 27437361) := by decide +kernel
private theorem projectionUG108_32_32_12_10_3 : pluckerChunk 108 32 32 12 140 10 16 cML_projectionUG108_32_32_12_10 rIL_projectionUG108_32_32_12_10 273 26 68 965656 27437361 = (1109192, 37576645) := by decide +kernel
private theorem projectionUG108_32_32_12_10_4 : pluckerChunk 108 32 32 12 140 10 16 cML_projectionUG108_32_32_12_10 rIL_projectionUG108_32_32_12_10 273 26 42 1109192 37576645 = (1119586, 38531872) := by decide +kernel
private theorem projectionUG108_32_32_12_10_5 : pluckerChunk 108 32 32 12 140 10 16 cML_projectionUG108_32_32_12_10 rIL_projectionUG108_32_32_12_10 273 26 16 1119586 38531872 = (1119586, 38531872) := by decide +kernel
private theorem projectionUG108_32_32_12_10_6 : pluckerChunk 108 32 32 12 140 10 16 cML_projectionUG108_32_32_12_10 rIL_projectionUG108_32_32_12_10 273 16 0 1119586 38531872 = (1119586, 38531872) := by decide +kernel
theorem projectionUG108_32_32_12_10 : pluckerUGFast 108 32 32 12 140 10 = (1119586, 38531872) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG108_32_32_12_10 root_projectionUG108_32_32_12_10 cm_projectionUG108_32_32_12_10 rl_projectionUG108_32_32_12_10
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_12_10_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_12_10_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_12_10_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_12_10_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_12_10_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_12_10_5]
  exact projectionUG108_32_32_12_10_6

end Koala7000.MiddleBanks
