import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part20
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats122_35_35_13 : triStatsFast 122 35 35 13 = (33971, 2359777, 747901) := by decide +kernel

private theorem projectionRank89_122_35_35_13_0 : triRankChunk 89 35 35 13 70 53 0 = 260532 := by decide +kernel
private theorem projectionRank89_122_35_35_13_1 : triRankChunk 89 35 35 13 53 0 260532 = 890364 := by decide +kernel
theorem projectionRank89_122_35_35_13 : triRankFastB 89 122 35 35 13 = 890364 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, projectionRank89_122_35_35_13_0]
  exact projectionRank89_122_35_35_13_1
private def cML_projectionUG122_35_35_13_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 244, 256, 267, 277, 286, 294, 301, 307, 312, 316, 319, 321]
private def rIL_projectionUG122_35_35_13_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308]
private theorem cMF_projectionUG122_35_35_13_11 : cFastB 35 35 13 157 35 35 = 322 := by decide +kernel
private theorem root_projectionUG122_35_35_13_11 : Nat.sqrt 322 = 17 := by decide +kernel
private theorem cm_projectionUG122_35_35_13_11 : buildCMid 35 35 13 157 (nmin (122 + 1) 35) 0 = cML_projectionUG122_35_35_13_11 := by decide +kernel
private theorem rl_projectionUG122_35_35_13_11 : buildRInf 11 322 200 1 = rIL_projectionUG122_35_35_13_11 := by decide +kernel
private theorem projectionUG122_35_35_13_11_0 : pluckerChunk 122 35 35 13 157 11 17 cML_projectionUG122_35_35_13_11 rIL_projectionUG122_35_35_13_11 322 26 166 0 0 = (172676, 2390156) := by decide +kernel
private theorem projectionUG122_35_35_13_11_1 : pluckerChunk 122 35 35 13 157 11 17 cML_projectionUG122_35_35_13_11 rIL_projectionUG122_35_35_13_11 322 26 140 172676 2390156 = (829952, 16218861) := by decide +kernel
private theorem projectionUG122_35_35_13_11_2 : pluckerChunk 122 35 35 13 157 11 17 cML_projectionUG122_35_35_13_11 rIL_projectionUG122_35_35_13_11 322 26 114 829952 16218861 = (1335080, 38690180) := by decide +kernel
private theorem projectionUG122_35_35_13_11_3 : pluckerChunk 122 35 35 13 157 11 17 cML_projectionUG122_35_35_13_11 rIL_projectionUG122_35_35_13_11 322 26 88 1335080 38690180 = (1622536, 58804287) := by decide +kernel
private theorem projectionUG122_35_35_13_11_4 : pluckerChunk 122 35 35 13 157 11 17 cML_projectionUG122_35_35_13_11 rIL_projectionUG122_35_35_13_11 322 26 62 1622536 58804287 = (1700339, 66068040) := by decide +kernel
private theorem projectionUG122_35_35_13_11_5 : pluckerChunk 122 35 35 13 157 11 17 cML_projectionUG122_35_35_13_11 rIL_projectionUG122_35_35_13_11 322 26 36 1700339 66068040 = (1700511, 66088193) := by decide +kernel
private theorem projectionUG122_35_35_13_11_6 : pluckerChunk 122 35 35 13 157 11 17 cML_projectionUG122_35_35_13_11 rIL_projectionUG122_35_35_13_11 322 26 10 1700511 66088193 = (1700511, 66088193) := by decide +kernel
private theorem projectionUG122_35_35_13_11_7 : pluckerChunk 122 35 35 13 157 11 17 cML_projectionUG122_35_35_13_11 rIL_projectionUG122_35_35_13_11 322 10 0 1700511 66088193 = (1700511, 66088193) := by decide +kernel
theorem projectionUG122_35_35_13_11 : pluckerUGFast 122 35 35 13 157 11 = (1700511, 66088193) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG122_35_35_13_11 root_projectionUG122_35_35_13_11 cm_projectionUG122_35_35_13_11 rl_projectionUG122_35_35_13_11
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_13_11_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_13_11_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_13_11_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_13_11_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_13_11_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_13_11_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_13_11_6]
  exact projectionUG122_35_35_13_11_7
private def cML_projectionUG122_35_35_13_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 244, 256, 267, 277, 286, 294, 301, 307, 312, 316, 319, 321]
private def rIL_projectionUG122_35_35_13_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303]
private theorem cMF_projectionUG122_35_35_13_13 : cFastB 35 35 13 157 35 35 = 322 := by decide +kernel
private theorem root_projectionUG122_35_35_13_13 : Nat.sqrt 322 = 17 := by decide +kernel
private theorem cm_projectionUG122_35_35_13_13 : buildCMid 35 35 13 157 (nmin (122 + 1) 35) 0 = cML_projectionUG122_35_35_13_13 := by decide +kernel
private theorem rl_projectionUG122_35_35_13_13 : buildRInf 13 322 200 1 = rIL_projectionUG122_35_35_13_13 := by decide +kernel
private theorem projectionUG122_35_35_13_13_0 : pluckerChunk 122 35 35 13 157 13 17 cML_projectionUG122_35_35_13_13 rIL_projectionUG122_35_35_13_13 322 26 166 0 0 = (169218, 2680824) := by decide +kernel
private theorem projectionUG122_35_35_13_13_1 : pluckerChunk 122 35 35 13 157 13 17 cML_projectionUG122_35_35_13_13 rIL_projectionUG122_35_35_13_13 322 26 140 169218 2680824 = (809781, 17531308) := by decide +kernel
private theorem projectionUG122_35_35_13_13_2 : pluckerChunk 122 35 35 13 157 13 17 cML_projectionUG122_35_35_13_13 rIL_projectionUG122_35_35_13_13 322 26 114 809781 17531308 = (1295695, 40262679) := by decide +kernel
private theorem projectionUG122_35_35_13_13_3 : pluckerChunk 122 35 35 13 157 13 17 cML_projectionUG122_35_35_13_13 rIL_projectionUG122_35_35_13_13 322 26 88 1295695 40262679 = (1563937, 59637710) := by decide +kernel
private theorem projectionUG122_35_35_13_13_4 : pluckerChunk 122 35 35 13 157 13 17 cML_projectionUG122_35_35_13_13 rIL_projectionUG122_35_35_13_13 322 26 62 1563937 59637710 = (1626536, 65597174) := by decide +kernel
private theorem projectionUG122_35_35_13_13_5 : pluckerChunk 122 35 35 13 157 13 17 cML_projectionUG122_35_35_13_13 rIL_projectionUG122_35_35_13_13 322 26 36 1626536 65597174 = (1626536, 65597174) := by decide +kernel
private theorem projectionUG122_35_35_13_13_6 : pluckerChunk 122 35 35 13 157 13 17 cML_projectionUG122_35_35_13_13 rIL_projectionUG122_35_35_13_13 322 26 10 1626536 65597174 = (1626536, 65597174) := by decide +kernel
private theorem projectionUG122_35_35_13_13_7 : pluckerChunk 122 35 35 13 157 13 17 cML_projectionUG122_35_35_13_13 rIL_projectionUG122_35_35_13_13 322 10 0 1626536 65597174 = (1626536, 65597174) := by decide +kernel
theorem projectionUG122_35_35_13_13 : pluckerUGFast 122 35 35 13 157 13 = (1626536, 65597174) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG122_35_35_13_13 root_projectionUG122_35_35_13_13 cm_projectionUG122_35_35_13_13 rl_projectionUG122_35_35_13_13
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_13_13_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_13_13_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_13_13_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_13_13_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_13_13_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_13_13_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_13_13_6]
  exact projectionUG122_35_35_13_13_7
private def cML_projectionUG122_35_35_13_17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 244, 256, 267, 277, 286, 294, 301, 307, 312, 316, 319, 321]
private def rIL_projectionUG122_35_35_13_17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297]
private theorem cMF_projectionUG122_35_35_13_17 : cFastB 35 35 13 157 35 35 = 322 := by decide +kernel
private theorem root_projectionUG122_35_35_13_17 : Nat.sqrt 322 = 17 := by decide +kernel
private theorem cm_projectionUG122_35_35_13_17 : buildCMid 35 35 13 157 (nmin (122 + 1) 35) 0 = cML_projectionUG122_35_35_13_17 := by decide +kernel
private theorem rl_projectionUG122_35_35_13_17 : buildRInf 17 322 200 1 = rIL_projectionUG122_35_35_13_17 := by decide +kernel
private theorem projectionUG122_35_35_13_17_0 : pluckerChunk 122 35 35 13 157 17 17 cML_projectionUG122_35_35_13_17 rIL_projectionUG122_35_35_13_17 322 26 166 0 0 = (162302, 3220664) := by decide +kernel
private theorem projectionUG122_35_35_13_17_1 : pluckerChunk 122 35 35 13 157 17 17 cML_projectionUG122_35_35_13_17 rIL_projectionUG122_35_35_13_17 322 26 140 162302 3220664 = (770872, 19832836) := by decide +kernel
private theorem projectionUG122_35_35_13_17_2 : pluckerChunk 122 35 35 13 157 17 17 cML_projectionUG122_35_35_13_17 rIL_projectionUG122_35_35_13_17 322 26 114 770872 19832836 = (1221452, 42798389) := by decide +kernel
private theorem projectionUG122_35_35_13_17_3 : pluckerChunk 122 35 35 13 157 17 17 cML_projectionUG122_35_35_13_17 rIL_projectionUG122_35_35_13_17 322 26 88 1221452 42798389 = (1454360, 60570228) := by decide +kernel
private theorem projectionUG122_35_35_13_17_4 : pluckerChunk 122 35 35 13 157 17 17 cML_projectionUG122_35_35_13_17 rIL_projectionUG122_35_35_13_17 322 26 62 1454360 60570228 = (1493570, 64434994) := by decide +kernel
private theorem projectionUG122_35_35_13_17_5 : pluckerChunk 122 35 35 13 157 17 17 cML_projectionUG122_35_35_13_17 rIL_projectionUG122_35_35_13_17 322 26 36 1493570 64434994 = (1493570, 64434994) := by decide +kernel
private theorem projectionUG122_35_35_13_17_6 : pluckerChunk 122 35 35 13 157 17 17 cML_projectionUG122_35_35_13_17 rIL_projectionUG122_35_35_13_17 322 26 10 1493570 64434994 = (1493570, 64434994) := by decide +kernel
private theorem projectionUG122_35_35_13_17_7 : pluckerChunk 122 35 35 13 157 17 17 cML_projectionUG122_35_35_13_17 rIL_projectionUG122_35_35_13_17 322 10 0 1493570 64434994 = (1493570, 64434994) := by decide +kernel
theorem projectionUG122_35_35_13_17 : pluckerUGFast 122 35 35 13 157 17 = (1493570, 64434994) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG122_35_35_13_17 root_projectionUG122_35_35_13_17 cm_projectionUG122_35_35_13_17 rl_projectionUG122_35_35_13_17
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_13_17_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_13_17_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_13_17_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_13_17_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_13_17_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_13_17_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_13_17_6]
  exact projectionUG122_35_35_13_17_7
theorem projectionStats122_36_36_15 : triStatsFast 122 36 36 15 = (36960, 2576376, 849432) := by decide +kernel

private theorem projectionRank89_122_36_36_15_0 : triRankChunk 89 36 36 15 70 53 0 = 287244 := by decide +kernel
private theorem projectionRank89_122_36_36_15_1 : triRankChunk 89 36 36 15 53 0 287244 = 963348 := by decide +kernel
theorem projectionRank89_122_36_36_15 : triRankFastB 89 122 36 36 15 = 963348 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, projectionRank89_122_36_36_15_0]
  exact projectionRank89_122_36_36_15_1
private def cML_projectionUG122_36_36_15_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_projectionUG122_36_36_15_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333]
private theorem cMF_projectionUG122_36_36_15_2 : cFastB 36 36 15 158 36 36 = 352 := by decide +kernel
private theorem root_projectionUG122_36_36_15_2 : Nat.sqrt 352 = 18 := by decide +kernel
private theorem cm_projectionUG122_36_36_15_2 : buildCMid 36 36 15 158 (nmin (122 + 1) 36) 0 = cML_projectionUG122_36_36_15_2 := by decide +kernel
private theorem rl_projectionUG122_36_36_15_2 : buildRInf 2 352 200 1 = rIL_projectionUG122_36_36_15_2 := by decide +kernel
private theorem projectionUG122_36_36_15_2_0 : pluckerChunk 122 36 36 15 158 2 18 cML_projectionUG122_36_36_15_2 rIL_projectionUG122_36_36_15_2 352 26 168 0 0 = (188237, 910979) := by decide +kernel
private theorem projectionUG122_36_36_15_2_1 : pluckerChunk 122 36 36 15 158 2 18 cML_projectionUG122_36_36_15_2 rIL_projectionUG122_36_36_15_2 352 26 142 188237 910979 = (983759, 8602442) := by decide +kernel
private theorem projectionUG122_36_36_15_2_2 : pluckerChunk 122 36 36 15 158 2 18 cML_projectionUG122_36_36_15_2 rIL_projectionUG122_36_36_15_2 352 26 116 983759 8602442 = (1676955, 28363395) := by decide +kernel
private theorem projectionUG122_36_36_15_2_3 : pluckerChunk 122 36 36 15 158 2 18 cML_projectionUG122_36_36_15_2 rIL_projectionUG122_36_36_15_2 352 26 90 1676955 28363395 = (2133489, 52969977) := by decide +kernel
private theorem projectionUG122_36_36_15_2_4 : pluckerChunk 122 36 36 15 158 2 18 cML_projectionUG122_36_36_15_2 rIL_projectionUG122_36_36_15_2 352 26 64 2133489 52969977 = (2352570, 70191269) := by decide +kernel
private theorem projectionUG122_36_36_15_2_5 : pluckerChunk 122 36 36 15 158 2 18 cML_projectionUG122_36_36_15_2 rIL_projectionUG122_36_36_15_2 352 26 38 2352570 70191269 = (2385240, 73458410) := by decide +kernel
private theorem projectionUG122_36_36_15_2_6 : pluckerChunk 122 36 36 15 158 2 18 cML_projectionUG122_36_36_15_2 rIL_projectionUG122_36_36_15_2 352 26 12 2385240 73458410 = (2385240, 73458410) := by decide +kernel
private theorem projectionUG122_36_36_15_2_7 : pluckerChunk 122 36 36 15 158 2 18 cML_projectionUG122_36_36_15_2 rIL_projectionUG122_36_36_15_2 352 12 0 2385240 73458410 = (2385240, 73458410) := by decide +kernel
theorem projectionUG122_36_36_15_2 : pluckerUGFast 122 36 36 15 158 2 = (2385240, 73458410) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG122_36_36_15_2 root_projectionUG122_36_36_15_2 cm_projectionUG122_36_36_15_2 rl_projectionUG122_36_36_15_2
  rw [show 36 + 158 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_36_36_15_2_0]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_36_36_15_2_1]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_36_36_15_2_2]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_36_36_15_2_3]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_36_36_15_2_4]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_36_36_15_2_5]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_36_36_15_2_6]
  exact projectionUG122_36_36_15_2_7
private def cML_projectionUG122_36_36_15_30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_projectionUG122_36_36_15_30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331]
private theorem cMF_projectionUG122_36_36_15_30 : cFastB 36 36 15 158 36 36 = 352 := by decide +kernel
private theorem root_projectionUG122_36_36_15_30 : Nat.sqrt 352 = 18 := by decide +kernel
private theorem cm_projectionUG122_36_36_15_30 : buildCMid 36 36 15 158 (nmin (122 + 1) 36) 0 = cML_projectionUG122_36_36_15_30 := by decide +kernel
private theorem rl_projectionUG122_36_36_15_30 : buildRInf 30 352 200 1 = rIL_projectionUG122_36_36_15_30 := by decide +kernel
private theorem projectionUG122_36_36_15_30_0 : pluckerChunk 122 36 36 15 158 30 18 cML_projectionUG122_36_36_15_30 rIL_projectionUG122_36_36_15_30 352 26 168 0 0 = (139825, 4593035) := by decide +kernel
private theorem projectionUG122_36_36_15_30_1 : pluckerChunk 122 36 36 15 158 30 18 cML_projectionUG122_36_36_15_30 rIL_projectionUG122_36_36_15_30 352 26 142 139825 4593035 = (685510, 26205494) := by decide +kernel
private theorem projectionUG122_36_36_15_30_2 : pluckerChunk 122 36 36 15 158 30 18 cML_projectionUG122_36_36_15_30 rIL_projectionUG122_36_36_15_30 352 26 116 685510 26205494 = (1064746, 49956936) := by decide +kernel
private theorem projectionUG122_36_36_15_30_3 : pluckerChunk 122 36 36 15 158 30 18 cML_projectionUG122_36_36_15_30 rIL_projectionUG122_36_36_15_30 352 26 90 1064746 49956936 = (1207326, 62378618) := by decide +kernel
private theorem projectionUG122_36_36_15_30_4 : pluckerChunk 122 36 36 15 158 30 18 cML_projectionUG122_36_36_15_30 rIL_projectionUG122_36_36_15_30 352 26 64 1207326 62378618 = (1211651, 62851220) := by decide +kernel
private theorem projectionUG122_36_36_15_30_5 : pluckerChunk 122 36 36 15 158 30 18 cML_projectionUG122_36_36_15_30 rIL_projectionUG122_36_36_15_30 352 26 38 1211651 62851220 = (1211651, 62851220) := by decide +kernel
private theorem projectionUG122_36_36_15_30_6 : pluckerChunk 122 36 36 15 158 30 18 cML_projectionUG122_36_36_15_30 rIL_projectionUG122_36_36_15_30 352 26 12 1211651 62851220 = (1211651, 62851220) := by decide +kernel
private theorem projectionUG122_36_36_15_30_7 : pluckerChunk 122 36 36 15 158 30 18 cML_projectionUG122_36_36_15_30 rIL_projectionUG122_36_36_15_30 352 12 0 1211651 62851220 = (1211651, 62851220) := by decide +kernel
theorem projectionUG122_36_36_15_30 : pluckerUGFast 122 36 36 15 158 30 = (1211651, 62851220) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG122_36_36_15_30 root_projectionUG122_36_36_15_30 cm_projectionUG122_36_36_15_30 rl_projectionUG122_36_36_15_30
  rw [show 36 + 158 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_36_36_15_30_0]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_36_36_15_30_1]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_36_36_15_30_2]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_36_36_15_30_3]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_36_36_15_30_4]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_36_36_15_30_5]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_36_36_15_30_6]
  exact projectionUG122_36_36_15_30_7
theorem projectionStats123_37_37_16 : triStatsFast 123 37 37 16 = (39457, 2779568, 935493) := by decide +kernel

private theorem projectionRank90_123_37_37_16_0 : triRankChunk 90 37 37 16 70 54 0 = 308149 := by decide +kernel
private theorem projectionRank90_123_37_37_16_1 : triRankChunk 90 37 37 16 54 0 308149 = 1040441 := by decide +kernel
theorem projectionRank90_123_37_37_16 : triRankFastB 90 123 37 37 16 = 1040441 := by
  apply triRankFastB_of_chunk
  rw [show 123 + 1 = 70 + 54 by decide, triRankChunk_add, Nat.zero_add, projectionRank90_123_37_37_16_0]
  exact projectionRank90_123_37_37_16_1
private def cML_projectionUG123_37_37_16_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 254, 269, 283, 296, 308, 319, 329, 338, 346, 353, 359, 364, 368, 371, 373]
private def rIL_projectionUG123_37_37_16_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371]
private theorem cMF_projectionUG123_37_37_16_2 : cFastB 37 37 16 160 37 37 = 374 := by decide +kernel
private theorem root_projectionUG123_37_37_16_2 : Nat.sqrt 374 = 19 := by decide +kernel
private theorem cm_projectionUG123_37_37_16_2 : buildCMid 37 37 16 160 (nmin (123 + 1) 37) 0 = cML_projectionUG123_37_37_16_2 := by decide +kernel
private theorem rl_projectionUG123_37_37_16_2 : buildRInf 2 374 200 1 = rIL_projectionUG123_37_37_16_2 := by decide +kernel
private theorem projectionUG123_37_37_16_2_0 : pluckerChunk 123 37 37 16 160 2 19 cML_projectionUG123_37_37_16_2 rIL_projectionUG123_37_37_16_2 374 26 171 0 0 = (189966, 919302) := by decide +kernel
private theorem projectionUG123_37_37_16_2_1 : pluckerChunk 123 37 37 16 160 2 19 cML_projectionUG123_37_37_16_2 rIL_projectionUG123_37_37_16_2 374 26 145 189966 919302 = (1027440, 8723121) := by decide +kernel
private theorem projectionUG123_37_37_16_2_2 : pluckerChunk 123 37 37 16 160 2 19 cML_projectionUG123_37_37_16_2 rIL_projectionUG123_37_37_16_2 374 26 119 1027440 8723121 = (1780226, 29319932) := by decide +kernel
private theorem projectionUG123_37_37_16_2_3 : pluckerChunk 123 37 37 16 160 2 19 cML_projectionUG123_37_37_16_2 rIL_projectionUG123_37_37_16_2 374 26 93 1780226 29319932 = (2282312, 55764415) := by decide +kernel
private theorem projectionUG123_37_37_16_2_4 : pluckerChunk 123 37 37 16 160 2 19 cML_projectionUG123_37_37_16_2 rIL_projectionUG123_37_37_16_2 374 26 67 2282312 55764415 = (2531914, 75102508) := by decide +kernel
private theorem projectionUG123_37_37_16_2_5 : pluckerChunk 123 37 37 16 160 2 19 cML_projectionUG123_37_37_16_2 rIL_projectionUG123_37_37_16_2 374 26 41 2531914 75102508 = (2575425, 79419057) := by decide +kernel
private theorem projectionUG123_37_37_16_2_6 : pluckerChunk 123 37 37 16 160 2 19 cML_projectionUG123_37_37_16_2 rIL_projectionUG123_37_37_16_2 374 26 15 2575425 79419057 = (2575425, 79419057) := by decide +kernel
private theorem projectionUG123_37_37_16_2_7 : pluckerChunk 123 37 37 16 160 2 19 cML_projectionUG123_37_37_16_2 rIL_projectionUG123_37_37_16_2 374 15 0 2575425 79419057 = (2575425, 79419057) := by decide +kernel
theorem projectionUG123_37_37_16_2 : pluckerUGFast 123 37 37 16 160 2 = (2575425, 79419057) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG123_37_37_16_2 root_projectionUG123_37_37_16_2 cm_projectionUG123_37_37_16_2 rl_projectionUG123_37_37_16_2
  rw [show 37 + 160 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_37_37_16_2_0]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_37_37_16_2_1]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_37_37_16_2_2]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_37_37_16_2_3]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_37_37_16_2_4]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_37_37_16_2_5]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_37_37_16_2_6]
  exact projectionUG123_37_37_16_2_7
private def cML_projectionUG123_37_37_16_18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 254, 269, 283, 296, 308, 319, 329, 338, 346, 353, 359, 364, 368, 371, 373]
private def rIL_projectionUG123_37_37_16_18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357]
private theorem cMF_projectionUG123_37_37_16_18 : cFastB 37 37 16 160 37 37 = 374 := by decide +kernel
private theorem root_projectionUG123_37_37_16_18 : Nat.sqrt 374 = 19 := by decide +kernel
private theorem cm_projectionUG123_37_37_16_18 : buildCMid 37 37 16 160 (nmin (123 + 1) 37) 0 = cML_projectionUG123_37_37_16_18 := by decide +kernel
private theorem rl_projectionUG123_37_37_16_18 : buildRInf 18 374 200 1 = rIL_projectionUG123_37_37_16_18 := by decide +kernel
private theorem projectionUG123_37_37_16_18_0 : pluckerChunk 123 37 37 16 160 18 19 cML_projectionUG123_37_37_16_18 rIL_projectionUG123_37_37_16_18 374 26 171 0 0 = (162302, 3382966) := by decide +kernel
private theorem projectionUG123_37_37_16_18_1 : pluckerChunk 123 37 37 16 160 18 19 cML_projectionUG123_37_37_16_18 rIL_projectionUG123_37_37_16_18 374 26 145 162302 3382966 = (844430, 21906512) := by decide +kernel
private theorem projectionUG123_37_37_16_18_2 : pluckerChunk 123 37 37 16 160 18 19 cML_projectionUG123_37_37_16_18 rIL_projectionUG123_37_37_16_18 374 26 119 844430 21906512 = (1378366, 48546541) := by decide +kernel
private theorem projectionUG123_37_37_16_18_3 : pluckerChunk 123 37 37 16 160 18 19 cML_projectionUG123_37_37_16_18 rIL_projectionUG123_37_37_16_18 374 26 93 1378366 48546541 = (1659478, 69704880) := by decide +kernel
private theorem projectionUG123_37_37_16_18_4 : pluckerChunk 123 37 37 16 160 18 19 cML_projectionUG123_37_37_16_18 rIL_projectionUG123_37_37_16_18 374 26 67 1659478 69704880 = (1712041, 74845566) := by decide +kernel
private theorem projectionUG123_37_37_16_18_5 : pluckerChunk 123 37 37 16 160 18 19 cML_projectionUG123_37_37_16_18 rIL_projectionUG123_37_37_16_18 374 26 41 1712041 74845566 = (1712041, 74845566) := by decide +kernel
private theorem projectionUG123_37_37_16_18_6 : pluckerChunk 123 37 37 16 160 18 19 cML_projectionUG123_37_37_16_18 rIL_projectionUG123_37_37_16_18 374 26 15 1712041 74845566 = (1712041, 74845566) := by decide +kernel
private theorem projectionUG123_37_37_16_18_7 : pluckerChunk 123 37 37 16 160 18 19 cML_projectionUG123_37_37_16_18 rIL_projectionUG123_37_37_16_18 374 15 0 1712041 74845566 = (1712041, 74845566) := by decide +kernel
theorem projectionUG123_37_37_16_18 : pluckerUGFast 123 37 37 16 160 18 = (1712041, 74845566) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG123_37_37_16_18 root_projectionUG123_37_37_16_18 cm_projectionUG123_37_37_16_18 rl_projectionUG123_37_37_16_18
  rw [show 37 + 160 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_37_37_16_18_0]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_37_37_16_18_1]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_37_37_16_18_2]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_37_37_16_18_3]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_37_37_16_18_4]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_37_37_16_18_5]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_37_37_16_18_6]
  exact projectionUG123_37_37_16_18_7
private def cML_projectionUG123_37_37_16_20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 254, 269, 283, 296, 308, 319, 329, 338, 346, 353, 359, 364, 368, 371, 373]
private def rIL_projectionUG123_37_37_16_20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362]
private theorem cMF_projectionUG123_37_37_16_20 : cFastB 37 37 16 160 37 37 = 374 := by decide +kernel
private theorem root_projectionUG123_37_37_16_20 : Nat.sqrt 374 = 19 := by decide +kernel
private theorem cm_projectionUG123_37_37_16_20 : buildCMid 37 37 16 160 (nmin (123 + 1) 37) 0 = cML_projectionUG123_37_37_16_20 := by decide +kernel
private theorem rl_projectionUG123_37_37_16_20 : buildRInf 20 374 200 1 = rIL_projectionUG123_37_37_16_20 := by decide +kernel
private theorem projectionUG123_37_37_16_20_0 : pluckerChunk 123 37 37 16 160 20 19 cML_projectionUG123_37_37_16_20 rIL_projectionUG123_37_37_16_20 374 26 171 0 0 = (158844, 3628680) := by decide +kernel
private theorem projectionUG123_37_37_16_20_1 : pluckerChunk 123 37 37 16 160 20 19 cML_projectionUG123_37_37_16_20 rIL_projectionUG123_37_37_16_20 374 26 145 158844 3628680 = (823598, 23016132) := by decide +kernel
private theorem projectionUG123_37_37_16_20_2 : pluckerChunk 123 37 37 16 160 20 19 cML_projectionUG123_37_37_16_20 rIL_projectionUG123_37_37_16_20 374 26 119 823598 23016132 = (1337852, 49702753) := by decide +kernel
private theorem projectionUG123_37_37_16_20_3 : pluckerChunk 123 37 37 16 160 20 19 cML_projectionUG123_37_37_16_20 rIL_projectionUG123_37_37_16_20 374 26 93 1337852 49702753 = (1599282, 69884170) := by decide +kernel
private theorem projectionUG123_37_37_16_20_4 : pluckerChunk 123 37 37 16 160 20 19 cML_projectionUG123_37_37_16_20 rIL_projectionUG123_37_37_16_20 374 26 67 1599282 69884170 = (1640509, 73984146) := by decide +kernel
private theorem projectionUG123_37_37_16_20_5 : pluckerChunk 123 37 37 16 160 20 19 cML_projectionUG123_37_37_16_20 rIL_projectionUG123_37_37_16_20 374 26 41 1640509 73984146 = (1640509, 73984146) := by decide +kernel
private theorem projectionUG123_37_37_16_20_6 : pluckerChunk 123 37 37 16 160 20 19 cML_projectionUG123_37_37_16_20 rIL_projectionUG123_37_37_16_20 374 26 15 1640509 73984146 = (1640509, 73984146) := by decide +kernel
private theorem projectionUG123_37_37_16_20_7 : pluckerChunk 123 37 37 16 160 20 19 cML_projectionUG123_37_37_16_20 rIL_projectionUG123_37_37_16_20 374 15 0 1640509 73984146 = (1640509, 73984146) := by decide +kernel
theorem projectionUG123_37_37_16_20 : pluckerUGFast 123 37 37 16 160 20 = (1640509, 73984146) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG123_37_37_16_20 root_projectionUG123_37_37_16_20 cm_projectionUG123_37_37_16_20 rl_projectionUG123_37_37_16_20
  rw [show 37 + 160 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_37_37_16_20_0]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_37_37_16_20_1]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_37_37_16_20_2]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_37_37_16_20_3]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_37_37_16_20_4]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_37_37_16_20_5]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_37_37_16_20_6]
  exact projectionUG123_37_37_16_20_7
theorem projectionStats123_38_38_16 : triStatsFast 123 38 38 16 = (41055, 2901611, 996217) := by decide +kernel

private theorem projectionRank90_123_38_38_16_0 : triRankChunk 90 38 38 16 70 54 0 = 325392 := by decide +kernel
private theorem projectionRank90_123_38_38_16_1 : triRankChunk 90 38 38 16 54 0 325392 = 1077677 := by decide +kernel
theorem projectionRank90_123_38_38_16 : triRankFastB 90 123 38 38 16 = 1077677 := by
  apply triRankFastB_of_chunk
  rw [show 123 + 1 = 70 + 54 by decide, triRankChunk_add, Nat.zero_add, projectionRank90_123_38_38_16_0]
  exact projectionRank90_123_38_38_16_1
private def cML_projectionUG123_38_38_16_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 271, 286, 300, 313, 325, 336, 346, 355, 363, 370, 376, 381, 385, 388, 390]
private def rIL_projectionUG123_38_38_16_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378]
private theorem cMF_projectionUG123_38_38_16_7 : cFastB 38 38 16 161 38 38 = 391 := by decide +kernel
private theorem root_projectionUG123_38_38_16_7 : Nat.sqrt 391 = 19 := by decide +kernel
private theorem cm_projectionUG123_38_38_16_7 : buildCMid 38 38 16 161 (nmin (123 + 1) 38) 0 = cML_projectionUG123_38_38_16_7 := by decide +kernel
private theorem rl_projectionUG123_38_38_16_7 : buildRInf 7 391 200 1 = rIL_projectionUG123_38_38_16_7 := by decide +kernel
private theorem projectionUG123_38_38_16_7_0 : pluckerChunk 123 38 38 16 161 7 19 cML_projectionUG123_38_38_16_7 rIL_projectionUG123_38_38_16_7 391 26 173 0 0 = (181321, 1784292) := by decide +kernel
private theorem projectionUG123_38_38_16_7_1 : pluckerChunk 123 38 38 16 161 7 19 cML_projectionUG123_38_38_16_7 rIL_projectionUG123_38_38_16_7 391 26 147 181321 1784292 = (988117, 13883811) := by decide +kernel
private theorem projectionUG123_38_38_16_7_2 : pluckerChunk 123 38 38 16 161 7 19 cML_projectionUG123_38_38_16_7 rIL_projectionUG123_38_38_16_7 391 26 121 988117 13883811 = (1685724, 38775041) := by decide +kernel
private theorem projectionUG123_38_38_16_7_3 : pluckerChunk 123 38 38 16 161 7 19 cML_projectionUG123_38_38_16_7 rIL_projectionUG123_38_38_16_7 391 26 95 1685724 38775041 = (2119131, 65314957) := by decide +kernel
private theorem projectionUG123_38_38_16_7_4 : pluckerChunk 123 38 38 16 161 7 19 cML_projectionUG123_38_38_16_7 rIL_projectionUG123_38_38_16_7 391 26 69 2119131 65314957 = (2290553, 79993319) := by decide +kernel
private theorem projectionUG123_38_38_16_7_5 : pluckerChunk 123 38 38 16 161 7 19 cML_projectionUG123_38_38_16_7 rIL_projectionUG123_38_38_16_7 391 26 43 2290553 79993319 = (2300892, 81099445) := by decide +kernel
private theorem projectionUG123_38_38_16_7_6 : pluckerChunk 123 38 38 16 161 7 19 cML_projectionUG123_38_38_16_7 rIL_projectionUG123_38_38_16_7 391 26 17 2300892 81099445 = (2300892, 81099445) := by decide +kernel
private theorem projectionUG123_38_38_16_7_7 : pluckerChunk 123 38 38 16 161 7 19 cML_projectionUG123_38_38_16_7 rIL_projectionUG123_38_38_16_7 391 17 0 2300892 81099445 = (2300892, 81099445) := by decide +kernel
theorem projectionUG123_38_38_16_7 : pluckerUGFast 123 38 38 16 161 7 = (2300892, 81099445) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG123_38_38_16_7 root_projectionUG123_38_38_16_7 cm_projectionUG123_38_38_16_7 rl_projectionUG123_38_38_16_7
  rw [show 38 + 161 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_7_0]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_7_1]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_7_2]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_7_3]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_7_4]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_7_5]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_7_6]
  exact projectionUG123_38_38_16_7_7
private def cML_projectionUG123_38_38_16_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 271, 286, 300, 313, 325, 336, 346, 355, 363, 370, 376, 381, 385, 388, 390]
private def rIL_projectionUG123_38_38_16_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376]
private theorem cMF_projectionUG123_38_38_16_8 : cFastB 38 38 16 161 38 38 = 391 := by decide +kernel
private theorem root_projectionUG123_38_38_16_8 : Nat.sqrt 391 = 19 := by decide +kernel
private theorem cm_projectionUG123_38_38_16_8 : buildCMid 38 38 16 161 (nmin (123 + 1) 38) 0 = cML_projectionUG123_38_38_16_8 := by decide +kernel
private theorem rl_projectionUG123_38_38_16_8 : buildRInf 8 391 200 1 = rIL_projectionUG123_38_38_16_8 := by decide +kernel
private theorem projectionUG123_38_38_16_8_0 : pluckerChunk 123 38 38 16 161 8 19 cML_projectionUG123_38_38_16_8 rIL_projectionUG123_38_38_16_8 391 26 173 0 0 = (179592, 1946916) := by decide +kernel
private theorem projectionUG123_38_38_16_8_1 : pluckerChunk 123 38 38 16 161 8 19 cML_projectionUG123_38_38_16_8 rIL_projectionUG123_38_38_16_8 391 26 147 179592 1946916 = (976241, 14796212) := by decide +kernel
private theorem projectionUG123_38_38_16_8_2 : pluckerChunk 123 38 38 16 161 8 19 cML_projectionUG123_38_38_16_8 rIL_projectionUG123_38_38_16_8 391 26 121 976241 14796212 = (1658485, 40177847) := by decide +kernel
private theorem projectionUG123_38_38_16_8_3 : pluckerChunk 123 38 38 16 161 8 19 cML_projectionUG123_38_38_16_8 rIL_projectionUG123_38_38_16_8 391 26 95 1658485 40177847 = (2076448, 66410417) := by decide +kernel
private theorem projectionUG123_38_38_16_8_4 : pluckerChunk 123 38 38 16 161 8 19 cML_projectionUG123_38_38_16_8 rIL_projectionUG123_38_38_16_8 391 26 69 2076448 66410417 = (2233189, 80054844) := by decide +kernel
private theorem projectionUG123_38_38_16_8_5 : pluckerChunk 123 38 38 16 161 8 19 cML_projectionUG123_38_38_16_8 rIL_projectionUG123_38_38_16_8 391 26 43 2233189 80054844 = (2240231, 80819494) := by decide +kernel
private theorem projectionUG123_38_38_16_8_6 : pluckerChunk 123 38 38 16 161 8 19 cML_projectionUG123_38_38_16_8 rIL_projectionUG123_38_38_16_8 391 26 17 2240231 80819494 = (2240231, 80819494) := by decide +kernel
private theorem projectionUG123_38_38_16_8_7 : pluckerChunk 123 38 38 16 161 8 19 cML_projectionUG123_38_38_16_8 rIL_projectionUG123_38_38_16_8 391 17 0 2240231 80819494 = (2240231, 80819494) := by decide +kernel
theorem projectionUG123_38_38_16_8 : pluckerUGFast 123 38 38 16 161 8 = (2240231, 80819494) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG123_38_38_16_8 root_projectionUG123_38_38_16_8 cm_projectionUG123_38_38_16_8 rl_projectionUG123_38_38_16_8
  rw [show 38 + 161 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_8_0]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_8_1]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_8_2]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_8_3]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_8_4]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_8_5]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_8_6]
  exact projectionUG123_38_38_16_8_7
private def cML_projectionUG123_38_38_16_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 271, 286, 300, 313, 325, 336, 346, 355, 363, 370, 376, 381, 385, 388, 390]
private def rIL_projectionUG123_38_38_16_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366]
private theorem cMF_projectionUG123_38_38_16_12 : cFastB 38 38 16 161 38 38 = 391 := by decide +kernel
private theorem root_projectionUG123_38_38_16_12 : Nat.sqrt 391 = 19 := by decide +kernel
private theorem cm_projectionUG123_38_38_16_12 : buildCMid 38 38 16 161 (nmin (123 + 1) 38) 0 = cML_projectionUG123_38_38_16_12 := by decide +kernel
private theorem rl_projectionUG123_38_38_16_12 : buildRInf 12 391 200 1 = rIL_projectionUG123_38_38_16_12 := by decide +kernel
private theorem projectionUG123_38_38_16_12_0 : pluckerChunk 123 38 38 16 161 12 19 cML_projectionUG123_38_38_16_12 rIL_projectionUG123_38_38_16_12 391 26 173 0 0 = (172676, 2562832) := by decide +kernel
private theorem projectionUG123_38_38_16_12_1 : pluckerChunk 123 38 38 16 161 12 19 cML_projectionUG123_38_38_16_12 rIL_projectionUG123_38_38_16_12 391 26 147 172676 2562832 = (930033, 18107770) := by decide +kernel
private theorem projectionUG123_38_38_16_12_2 : pluckerChunk 123 38 38 16 161 12 19 cML_projectionUG123_38_38_16_12 rIL_projectionUG123_38_38_16_12 391 26 121 930033 18107770 = (1558544, 44834444) := by decide +kernel
private theorem projectionUG123_38_38_16_12_3 : pluckerChunk 123 38 38 16 161 12 19 cML_projectionUG123_38_38_16_12 rIL_projectionUG123_38_38_16_12 391 26 95 1558544 44834444 = (1922739, 69618294) := by decide +kernel
private theorem projectionUG123_38_38_16_12_4 : pluckerChunk 123 38 38 16 161 12 19 cML_projectionUG123_38_38_16_12 rIL_projectionUG123_38_38_16_12 391 26 69 1922739 69618294 = (2030693, 79530822) := by decide +kernel
private theorem projectionUG123_38_38_16_12_5 : pluckerChunk 123 38 38 16 161 12 19 cML_projectionUG123_38_38_16_12 rIL_projectionUG123_38_38_16_12 391 26 43 2030693 79530822 = (2031544, 79628711) := by decide +kernel
private theorem projectionUG123_38_38_16_12_6 : pluckerChunk 123 38 38 16 161 12 19 cML_projectionUG123_38_38_16_12 rIL_projectionUG123_38_38_16_12 391 26 17 2031544 79628711 = (2031544, 79628711) := by decide +kernel
private theorem projectionUG123_38_38_16_12_7 : pluckerChunk 123 38 38 16 161 12 19 cML_projectionUG123_38_38_16_12 rIL_projectionUG123_38_38_16_12 391 17 0 2031544 79628711 = (2031544, 79628711) := by decide +kernel
theorem projectionUG123_38_38_16_12 : pluckerUGFast 123 38 38 16 161 12 = (2031544, 79628711) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG123_38_38_16_12 root_projectionUG123_38_38_16_12 cm_projectionUG123_38_38_16_12 rl_projectionUG123_38_38_16_12
  rw [show 38 + 161 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_12_0]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_12_1]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_12_2]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_12_3]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_12_4]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_12_5]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_12_6]
  exact projectionUG123_38_38_16_12_7
private def cML_projectionUG123_38_38_16_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 271, 286, 300, 313, 325, 336, 346, 355, 363, 370, 376, 381, 385, 388, 390]
private def rIL_projectionUG123_38_38_16_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377]
private theorem cMF_projectionUG123_38_38_16_13 : cFastB 38 38 16 161 38 38 = 391 := by decide +kernel
private theorem root_projectionUG123_38_38_16_13 : Nat.sqrt 391 = 19 := by decide +kernel
private theorem cm_projectionUG123_38_38_16_13 : buildCMid 38 38 16 161 (nmin (123 + 1) 38) 0 = cML_projectionUG123_38_38_16_13 := by decide +kernel
private theorem rl_projectionUG123_38_38_16_13 : buildRInf 13 391 200 1 = rIL_projectionUG123_38_38_16_13 := by decide +kernel
private theorem projectionUG123_38_38_16_13_0 : pluckerChunk 123 38 38 16 161 13 19 cML_projectionUG123_38_38_16_13 rIL_projectionUG123_38_38_16_13 391 26 173 0 0 = (170947, 2708166) := by decide +kernel
private theorem projectionUG123_38_38_16_13_1 : pluckerChunk 123 38 38 16 161 13 19 cML_projectionUG123_38_38_16_13 rIL_projectionUG123_38_38_16_13 391 26 147 170947 2708166 = (918804, 18855391) := by decide +kernel
private theorem projectionUG123_38_38_16_13_2 : pluckerChunk 123 38 38 16 161 13 19 cML_projectionUG123_38_38_16_13 rIL_projectionUG123_38_38_16_13 391 26 121 918804 18855391 = (1535433, 45798671) := by decide +kernel
private theorem projectionUG123_38_38_16_13_3 : pluckerChunk 123 38 38 16 161 13 19 cML_projectionUG123_38_38_16_13 rIL_projectionUG123_38_38_16_13 391 26 95 1535433 45798671 = (1887746, 70181263) := by decide +kernel
private theorem projectionUG123_38_38_16_13_4 : pluckerChunk 123 38 38 16 161 13 19 cML_projectionUG123_38_38_16_13 rIL_projectionUG123_38_38_16_13 391 26 69 1887746 70181263 = (1985673, 79270110) := by decide +kernel
private theorem projectionUG123_38_38_16_13_5 : pluckerChunk 123 38 38 16 161 13 19 cML_projectionUG123_38_38_16_13 rIL_projectionUG123_38_38_16_13 391 26 43 1985673 79270110 = (1986062, 79315511) := by decide +kernel
private theorem projectionUG123_38_38_16_13_6 : pluckerChunk 123 38 38 16 161 13 19 cML_projectionUG123_38_38_16_13 rIL_projectionUG123_38_38_16_13 391 26 17 1986062 79315511 = (1986062, 79315511) := by decide +kernel
private theorem projectionUG123_38_38_16_13_7 : pluckerChunk 123 38 38 16 161 13 19 cML_projectionUG123_38_38_16_13 rIL_projectionUG123_38_38_16_13 391 17 0 1986062 79315511 = (1986062, 79315511) := by decide +kernel
theorem projectionUG123_38_38_16_13 : pluckerUGFast 123 38 38 16 161 13 = (1986062, 79315511) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG123_38_38_16_13 root_projectionUG123_38_38_16_13 cm_projectionUG123_38_38_16_13 rl_projectionUG123_38_38_16_13
  rw [show 38 + 161 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_13_0]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_13_1]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_13_2]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_13_3]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_13_4]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_13_5]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG123_38_38_16_13_6]
  exact projectionUG123_38_38_16_13_7

end Koala7000.MiddleBanks
