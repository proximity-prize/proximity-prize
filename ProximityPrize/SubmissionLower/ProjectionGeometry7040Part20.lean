import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part2
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats119_35_35_14 : triStatsFast 119 35 35 14 = (33825, 2298835, 751870) := by decide +kernel

private theorem projectionRank87_119_35_35_14_0 : triRankChunk 87 35 35 14 70 50 0 = 278991 := by decide +kernel
private theorem projectionRank87_119_35_35_14_1 : triRankChunk 87 35 35 14 50 0 278991 = 865181 := by decide +kernel
theorem projectionRank87_119_35_35_14 : triRankFastB 87 119 35 35 14 = 865181 := by
  apply triRankFastB_of_chunk
  rw [show 119 + 1 = 70 + 50 by decide, triRankChunk_add, Nat.zero_add, projectionRank87_119_35_35_14_0]
  exact projectionRank87_119_35_35_14_1
private def cML_projectionUG119_35_35_14_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_projectionUG119_35_35_14_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312]
private theorem cMF_projectionUG119_35_35_14_8 : cFastB 35 35 14 154 35 35 = 330 := by decide +kernel
private theorem root_projectionUG119_35_35_14_8 : Nat.sqrt 330 = 18 := by decide +kernel
private theorem cm_projectionUG119_35_35_14_8 : buildCMid 35 35 14 154 (nmin (119 + 1) 35) 0 = cML_projectionUG119_35_35_14_8 := by decide +kernel
private theorem rl_projectionUG119_35_35_14_8 : buildRInf 8 330 200 1 = rIL_projectionUG119_35_35_14_8 := by decide +kernel
private theorem projectionUG119_35_35_14_8_0 : pluckerChunk 119 35 35 14 154 8 18 cML_projectionUG119_35_35_14_8 rIL_projectionUG119_35_35_14_8 330 26 163 0 0 = (172676, 1872128) := by decide +kernel
private theorem projectionUG119_35_35_14_8_1 : pluckerChunk 119 35 35 14 154 8 18 cML_projectionUG119_35_35_14_8 rIL_projectionUG119_35_35_14_8 330 26 137 172676 1872128 = (848262, 13695705) := by decide +kernel
private theorem projectionUG119_35_35_14_8_2 : pluckerChunk 119 35 35 14 154 8 18 cML_projectionUG119_35_35_14_8 rIL_projectionUG119_35_35_14_8 330 26 111 848262 13695705 = (1375204, 34951966) := by decide +kernel
private theorem projectionUG119_35_35_14_8_3 : pluckerChunk 119 35 35 14 154 8 18 cML_projectionUG119_35_35_14_8 rIL_projectionUG119_35_35_14_8 330 26 85 1375204 34951966 = (1679066, 54943431) := by decide +kernel
private theorem projectionUG119_35_35_14_8_4 : pluckerChunk 119 35 35 14 154 8 18 cML_projectionUG119_35_35_14_8 rIL_projectionUG119_35_35_14_8 330 26 59 1679066 54943431 = (1767498, 62837492) := by decide +kernel
private theorem projectionUG119_35_35_14_8_5 : pluckerChunk 119 35 35 14 154 8 18 cML_projectionUG119_35_35_14_8 rIL_projectionUG119_35_35_14_8 330 26 33 1767498 62837492 = (1768164, 62911870) := by decide +kernel
private theorem projectionUG119_35_35_14_8_6 : pluckerChunk 119 35 35 14 154 8 18 cML_projectionUG119_35_35_14_8 rIL_projectionUG119_35_35_14_8 330 26 7 1768164 62911870 = (1768164, 62911870) := by decide +kernel
private theorem projectionUG119_35_35_14_8_7 : pluckerChunk 119 35 35 14 154 8 18 cML_projectionUG119_35_35_14_8 rIL_projectionUG119_35_35_14_8 330 7 0 1768164 62911870 = (1768164, 62911870) := by decide +kernel
theorem projectionUG119_35_35_14_8 : pluckerUGFast 119 35 35 14 154 8 = (1768164, 62911870) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG119_35_35_14_8 root_projectionUG119_35_35_14_8 cm_projectionUG119_35_35_14_8 rl_projectionUG119_35_35_14_8
  rw [show 35 + 154 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_8_0]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_8_1]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_8_2]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_8_3]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_8_4]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_8_5]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_8_6]
  exact projectionUG119_35_35_14_8_7
private def cML_projectionUG119_35_35_14_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_projectionUG119_35_35_14_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308]
private theorem cMF_projectionUG119_35_35_14_11 : cFastB 35 35 14 154 35 35 = 330 := by decide +kernel
private theorem root_projectionUG119_35_35_14_11 : Nat.sqrt 330 = 18 := by decide +kernel
private theorem cm_projectionUG119_35_35_14_11 : buildCMid 35 35 14 154 (nmin (119 + 1) 35) 0 = cML_projectionUG119_35_35_14_11 := by decide +kernel
private theorem rl_projectionUG119_35_35_14_11 : buildRInf 11 330 200 1 = rIL_projectionUG119_35_35_14_11 := by decide +kernel
private theorem projectionUG119_35_35_14_11_0 : pluckerChunk 119 35 35 14 154 11 18 cML_projectionUG119_35_35_14_11 rIL_projectionUG119_35_35_14_11 330 26 163 0 0 = (167489, 2318504) := by decide +kernel
private theorem projectionUG119_35_35_14_11_1 : pluckerChunk 119 35 35 14 154 11 18 cML_projectionUG119_35_35_14_11 rIL_projectionUG119_35_35_14_11 330 26 137 167489 2318504 = (816059, 15860060) := by decide +kernel
private theorem projectionUG119_35_35_14_11_2 : pluckerChunk 119 35 35 14 154 11 18 cML_projectionUG119_35_35_14_11 rIL_projectionUG119_35_35_14_11 330 26 111 816059 15860060 = (1309695, 37696589) := by decide +kernel
private theorem projectionUG119_35_35_14_11_3 : pluckerChunk 119 35 35 14 154 11 18 cML_projectionUG119_35_35_14_11 rIL_projectionUG119_35_35_14_11 330 26 85 1309695 37696589 = (1580251, 56536410) := by decide +kernel
private theorem projectionUG119_35_35_14_11_4 : pluckerChunk 119 35 35 14 154 11 18 cML_projectionUG119_35_35_14_11 rIL_projectionUG119_35_35_14_11 330 26 59 1580251 56536410 = (1641873, 62234478) := by decide +kernel
private theorem projectionUG119_35_35_14_11_5 : pluckerChunk 119 35 35 14 154 11 18 cML_projectionUG119_35_35_14_11 rIL_projectionUG119_35_35_14_11 330 26 33 1641873 62234478 = (1641873, 62234478) := by decide +kernel
private theorem projectionUG119_35_35_14_11_6 : pluckerChunk 119 35 35 14 154 11 18 cML_projectionUG119_35_35_14_11 rIL_projectionUG119_35_35_14_11 330 26 7 1641873 62234478 = (1641873, 62234478) := by decide +kernel
private theorem projectionUG119_35_35_14_11_7 : pluckerChunk 119 35 35 14 154 11 18 cML_projectionUG119_35_35_14_11 rIL_projectionUG119_35_35_14_11 330 7 0 1641873 62234478 = (1641873, 62234478) := by decide +kernel
theorem projectionUG119_35_35_14_11 : pluckerUGFast 119 35 35 14 154 11 = (1641873, 62234478) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG119_35_35_14_11 root_projectionUG119_35_35_14_11 cm_projectionUG119_35_35_14_11 rl_projectionUG119_35_35_14_11
  rw [show 35 + 154 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_11_0]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_11_1]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_11_2]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_11_3]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_11_4]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_11_5]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_11_6]
  exact projectionUG119_35_35_14_11_7
private def cML_projectionUG119_35_35_14_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_projectionUG119_35_35_14_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318]
private theorem cMF_projectionUG119_35_35_14_12 : cFastB 35 35 14 154 35 35 = 330 := by decide +kernel
private theorem root_projectionUG119_35_35_14_12 : Nat.sqrt 330 = 18 := by decide +kernel
private theorem cm_projectionUG119_35_35_14_12 : buildCMid 35 35 14 154 (nmin (119 + 1) 35) 0 = cML_projectionUG119_35_35_14_12 := by decide +kernel
private theorem rl_projectionUG119_35_35_14_12 : buildRInf 12 330 200 1 = rIL_projectionUG119_35_35_14_12 := by decide +kernel
private theorem projectionUG119_35_35_14_12_0 : pluckerChunk 119 35 35 14 154 12 18 cML_projectionUG119_35_35_14_12 rIL_projectionUG119_35_35_14_12 330 26 163 0 0 = (165760, 2460380) := by decide +kernel
private theorem projectionUG119_35_35_14_12_1 : pluckerChunk 119 35 35 14 154 12 18 cML_projectionUG119_35_35_14_12 rIL_projectionUG119_35_35_14_12 330 26 137 165760 2460380 = (805709, 16514288) := by decide +kernel
private theorem projectionUG119_35_35_14_12_2 : pluckerChunk 119 35 35 14 154 12 18 cML_projectionUG119_35_35_14_12 rIL_projectionUG119_35_35_14_12 330 26 111 805709 16514288 = (1289335, 38471509) := by decide +kernel
private theorem projectionUG119_35_35_14_12_3 : pluckerChunk 119 35 35 14 154 12 18 cML_projectionUG119_35_35_14_12 rIL_projectionUG119_35_35_14_12 330 26 85 1289335 38471509 = (1549881, 56911502) := by decide +kernel
private theorem projectionUG119_35_35_14_12_4 : pluckerChunk 119 35 35 14 154 12 18 cML_projectionUG119_35_35_14_12 rIL_projectionUG119_35_35_14_12 330 26 59 1549881 56911502 = (1604342, 61997978) := by decide +kernel
private theorem projectionUG119_35_35_14_12_5 : pluckerChunk 119 35 35 14 154 12 18 cML_projectionUG119_35_35_14_12 rIL_projectionUG119_35_35_14_12 330 26 33 1604342 61997978 = (1604342, 61997978) := by decide +kernel
private theorem projectionUG119_35_35_14_12_6 : pluckerChunk 119 35 35 14 154 12 18 cML_projectionUG119_35_35_14_12 rIL_projectionUG119_35_35_14_12 330 26 7 1604342 61997978 = (1604342, 61997978) := by decide +kernel
private theorem projectionUG119_35_35_14_12_7 : pluckerChunk 119 35 35 14 154 12 18 cML_projectionUG119_35_35_14_12 rIL_projectionUG119_35_35_14_12 330 7 0 1604342 61997978 = (1604342, 61997978) := by decide +kernel
theorem projectionUG119_35_35_14_12 : pluckerUGFast 119 35 35 14 154 12 = (1604342, 61997978) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG119_35_35_14_12 root_projectionUG119_35_35_14_12 cm_projectionUG119_35_35_14_12 rl_projectionUG119_35_35_14_12
  rw [show 35 + 154 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_12_0]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_12_1]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_12_2]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_12_3]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_12_4]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_12_5]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_12_6]
  exact projectionUG119_35_35_14_12_7
private def cML_projectionUG119_35_35_14_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_projectionUG119_35_35_14_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327]
private theorem cMF_projectionUG119_35_35_14_13 : cFastB 35 35 14 154 35 35 = 330 := by decide +kernel
private theorem root_projectionUG119_35_35_14_13 : Nat.sqrt 330 = 18 := by decide +kernel
private theorem cm_projectionUG119_35_35_14_13 : buildCMid 35 35 14 154 (nmin (119 + 1) 35) 0 = cML_projectionUG119_35_35_14_13 := by decide +kernel
private theorem rl_projectionUG119_35_35_14_13 : buildRInf 13 330 200 1 = rIL_projectionUG119_35_35_14_13 := by decide +kernel
private theorem projectionUG119_35_35_14_13_0 : pluckerChunk 119 35 35 14 154 13 18 cML_projectionUG119_35_35_14_13 rIL_projectionUG119_35_35_14_13 330 26 163 0 0 = (164031, 2598798) := by decide +kernel
private theorem projectionUG119_35_35_14_13_1 : pluckerChunk 119 35 35 14 154 13 18 cML_projectionUG119_35_35_14_13 rIL_projectionUG119_35_35_14_13 330 26 137 164031 2598798 = (795474, 17140751) := by decide +kernel
private theorem projectionUG119_35_35_14_13_2 : pluckerChunk 119 35 35 14 154 13 18 cML_projectionUG119_35_35_14_13 rIL_projectionUG119_35_35_14_13 330 26 111 795474 17140751 = (1269350, 39192794) := by decide +kernel
private theorem projectionUG119_35_35_14_13_3 : pluckerChunk 119 35 35 14 154 13 18 cML_projectionUG119_35_35_14_13 rIL_projectionUG119_35_35_14_13 330 26 85 1269350 39192794 = (1520146, 57220609) := by decide +kernel
private theorem projectionUG119_35_35_14_13_4 : pluckerChunk 119 35 35 14 154 13 18 cML_projectionUG119_35_35_14_13 rIL_projectionUG119_35_35_14_13 330 26 59 1520146 57220609 = (1568081, 61741494) := by decide +kernel
private theorem projectionUG119_35_35_14_13_5 : pluckerChunk 119 35 35 14 154 13 18 cML_projectionUG119_35_35_14_13 rIL_projectionUG119_35_35_14_13 330 26 33 1568081 61741494 = (1568081, 61741494) := by decide +kernel
private theorem projectionUG119_35_35_14_13_6 : pluckerChunk 119 35 35 14 154 13 18 cML_projectionUG119_35_35_14_13 rIL_projectionUG119_35_35_14_13 330 26 7 1568081 61741494 = (1568081, 61741494) := by decide +kernel
private theorem projectionUG119_35_35_14_13_7 : pluckerChunk 119 35 35 14 154 13 18 cML_projectionUG119_35_35_14_13 rIL_projectionUG119_35_35_14_13 330 7 0 1568081 61741494 = (1568081, 61741494) := by decide +kernel
theorem projectionUG119_35_35_14_13 : pluckerUGFast 119 35 35 14 154 13 = (1568081, 61741494) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG119_35_35_14_13 root_projectionUG119_35_35_14_13 cm_projectionUG119_35_35_14_13 rl_projectionUG119_35_35_14_13
  rw [show 35 + 154 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_13_0]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_13_1]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_13_2]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_13_3]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_13_4]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_13_5]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_35_35_14_13_6]
  exact projectionUG119_35_35_14_13_7
theorem projectionStats120_37_37_16 : triStatsFast 120 37 37 16 = (38335, 2642684, 908208) := by decide +kernel

private theorem projectionRank88_120_37_37_16_0 : triRankChunk 88 37 37 16 70 51 0 = 321976 := by decide +kernel
private theorem projectionRank88_120_37_37_16_1 : triRankChunk 88 37 37 16 51 0 321976 = 987322 := by decide +kernel
theorem projectionRank88_120_37_37_16 : triRankFastB 88 120 37 37 16 = 987322 := by
  apply triRankFastB_of_chunk
  rw [show 120 + 1 = 70 + 51 by decide, triRankChunk_add, Nat.zero_add, projectionRank88_120_37_37_16_0]
  exact projectionRank88_120_37_37_16_1
private def cML_projectionUG120_37_37_16_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 254, 269, 283, 296, 308, 319, 329, 338, 346, 353, 359, 364, 368, 371, 373]
private def rIL_projectionUG120_37_37_16_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361]
private theorem cMF_projectionUG120_37_37_16_0 : cFastB 37 37 16 157 37 37 = 374 := by decide +kernel
private theorem root_projectionUG120_37_37_16_0 : Nat.sqrt 374 = 19 := by decide +kernel
private theorem cm_projectionUG120_37_37_16_0 : buildCMid 37 37 16 157 (nmin (120 + 1) 37) 0 = cML_projectionUG120_37_37_16_0 := by decide +kernel
private theorem rl_projectionUG120_37_37_16_0 : buildRInf 0 374 200 1 = rIL_projectionUG120_37_37_16_0 := by decide +kernel
private theorem projectionUG120_37_37_16_0_0 : pluckerChunk 120 37 37 16 157 0 19 cML_projectionUG120_37_37_16_0 rIL_projectionUG120_37_37_16_0 374 26 168 0 0 = (188237, 534505) := by decide +kernel
private theorem projectionUG120_37_37_16_0_1 : pluckerChunk 120 37 37 16 157 0 19 cML_projectionUG120_37_37_16_0 rIL_projectionUG120_37_37_16_0 374 26 142 188237 534505 = (1021835, 6218925) := by decide +kernel
private theorem projectionUG120_37_37_16_0_2 : pluckerChunk 120 37 37 16 157 0 19 cML_projectionUG120_37_37_16_0 rIL_projectionUG120_37_37_16_0 374 26 116 1021835 6218925 = (1792077, 23649078) := by decide +kernel
private theorem projectionUG120_37_37_16_0_3 : pluckerChunk 120 37 37 16 157 0 19 cML_projectionUG120_37_37_16_0 rIL_projectionUG120_37_37_16_0 374 26 90 1792077 23649078 = (2315223, 48487385) := by decide +kernel
private theorem projectionUG120_37_37_16_0_4 : pluckerChunk 120 37 37 16 157 0 19 cML_projectionUG120_37_37_16_0 rIL_projectionUG120_37_37_16_0 374 26 64 2315223 48487385 = (2585840, 68067329) := by decide +kernel
private theorem projectionUG120_37_37_16_0_5 : pluckerChunk 120 37 37 16 157 0 19 cML_projectionUG120_37_37_16_0 rIL_projectionUG120_37_37_16_0 374 26 38 2585840 68067329 = (2641974, 73367246) := by decide +kernel
private theorem projectionUG120_37_37_16_0_6 : pluckerChunk 120 37 37 16 157 0 19 cML_projectionUG120_37_37_16_0 rIL_projectionUG120_37_37_16_0 374 26 12 2641974 73367246 = (2641987, 73368782) := by decide +kernel
private theorem projectionUG120_37_37_16_0_7 : pluckerChunk 120 37 37 16 157 0 19 cML_projectionUG120_37_37_16_0 rIL_projectionUG120_37_37_16_0 374 12 0 2641987 73368782 = (2641987, 73368782) := by decide +kernel
theorem projectionUG120_37_37_16_0 : pluckerUGFast 120 37 37 16 157 0 = (2641987, 73368782) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG120_37_37_16_0 root_projectionUG120_37_37_16_0 cm_projectionUG120_37_37_16_0 rl_projectionUG120_37_37_16_0
  rw [show 37 + 157 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, projectionUG120_37_37_16_0_0]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, projectionUG120_37_37_16_0_1]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, projectionUG120_37_37_16_0_2]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, projectionUG120_37_37_16_0_3]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, projectionUG120_37_37_16_0_4]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, projectionUG120_37_37_16_0_5]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, projectionUG120_37_37_16_0_6]
  exact projectionUG120_37_37_16_0_7
private def cML_projectionUG120_37_37_16_20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 254, 269, 283, 296, 308, 319, 329, 338, 346, 353, 359, 364, 368, 371, 373]
private def rIL_projectionUG120_37_37_16_20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362]
private theorem cMF_projectionUG120_37_37_16_20 : cFastB 37 37 16 157 37 37 = 374 := by decide +kernel
private theorem root_projectionUG120_37_37_16_20 : Nat.sqrt 374 = 19 := by decide +kernel
private theorem cm_projectionUG120_37_37_16_20 : buildCMid 37 37 16 157 (nmin (120 + 1) 37) 0 = cML_projectionUG120_37_37_16_20 := by decide +kernel
private theorem rl_projectionUG120_37_37_16_20 : buildRInf 20 374 200 1 = rIL_projectionUG120_37_37_16_20 := by decide +kernel
private theorem projectionUG120_37_37_16_20_0 : pluckerChunk 120 37 37 16 157 20 19 cML_projectionUG120_37_37_16_20 rIL_projectionUG120_37_37_16_20 374 26 168 0 0 = (153657, 3510345) := by decide +kernel
private theorem projectionUG120_37_37_16_20_1 : pluckerChunk 120 37 37 16 157 20 19 cML_projectionUG120_37_37_16_20 rIL_projectionUG120_37_37_16_20 374 26 142 153657 3510345 = (792539, 22138113) := by decide +kernel
private theorem projectionUG120_37_37_16_20_2 : pluckerChunk 120 37 37 16 157 20 19 cML_projectionUG120_37_37_16_20 rIL_projectionUG120_37_37_16_20 374 26 116 792539 22138113 = (1277621, 47289850) := by decide +kernel
private theorem projectionUG120_37_37_16_20_3 : pluckerChunk 120 37 37 16 157 20 19 cML_projectionUG120_37_37_16_20 rIL_projectionUG120_37_37_16_20 374 26 90 1277621 47289850 = (1509895, 65178977) := by decide +kernel
private theorem projectionUG120_37_37_16_20_4 : pluckerChunk 120 37 37 16 157 20 19 cML_projectionUG120_37_37_16_20 rIL_projectionUG120_37_37_16_20 374 26 64 1509895 65178977 = (1537210, 67882393) := by decide +kernel
private theorem projectionUG120_37_37_16_20_5 : pluckerChunk 120 37 37 16 157 20 19 cML_projectionUG120_37_37_16_20 rIL_projectionUG120_37_37_16_20 374 26 38 1537210 67882393 = (1537210, 67882393) := by decide +kernel
private theorem projectionUG120_37_37_16_20_6 : pluckerChunk 120 37 37 16 157 20 19 cML_projectionUG120_37_37_16_20 rIL_projectionUG120_37_37_16_20 374 26 12 1537210 67882393 = (1537210, 67882393) := by decide +kernel
private theorem projectionUG120_37_37_16_20_7 : pluckerChunk 120 37 37 16 157 20 19 cML_projectionUG120_37_37_16_20 rIL_projectionUG120_37_37_16_20 374 12 0 1537210 67882393 = (1537210, 67882393) := by decide +kernel
theorem projectionUG120_37_37_16_20 : pluckerUGFast 120 37 37 16 157 20 = (1537210, 67882393) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG120_37_37_16_20 root_projectionUG120_37_37_16_20 cm_projectionUG120_37_37_16_20 rl_projectionUG120_37_37_16_20
  rw [show 37 + 157 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, projectionUG120_37_37_16_20_0]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, projectionUG120_37_37_16_20_1]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, projectionUG120_37_37_16_20_2]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, projectionUG120_37_37_16_20_3]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, projectionUG120_37_37_16_20_4]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, projectionUG120_37_37_16_20_5]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, projectionUG120_37_37_16_20_6]
  exact projectionUG120_37_37_16_20_7
private def cML_projectionUG120_37_37_16_26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 254, 269, 283, 296, 308, 319, 329, 338, 346, 353, 359, 364, 368, 371, 373]
private def rIL_projectionUG120_37_37_16_26 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363]
private theorem cMF_projectionUG120_37_37_16_26 : cFastB 37 37 16 157 37 37 = 374 := by decide +kernel
private theorem root_projectionUG120_37_37_16_26 : Nat.sqrt 374 = 19 := by decide +kernel
private theorem cm_projectionUG120_37_37_16_26 : buildCMid 37 37 16 157 (nmin (120 + 1) 37) 0 = cML_projectionUG120_37_37_16_26 := by decide +kernel
private theorem rl_projectionUG120_37_37_16_26 : buildRInf 26 374 200 1 = rIL_projectionUG120_37_37_16_26 := by decide +kernel
private theorem projectionUG120_37_37_16_26_0 : pluckerChunk 120 37 37 16 157 26 19 cML_projectionUG120_37_37_16_26 rIL_projectionUG120_37_37_16_26 374 26 168 0 0 = (143283, 4133373) := by decide +kernel
private theorem projectionUG120_37_37_16_26_1 : pluckerChunk 120 37 37 16 157 26 19 cML_projectionUG120_37_37_16_26 rIL_projectionUG120_37_37_16_26 374 26 142 143283 4133373 = (730405, 24765141) := by decide +kernel
private theorem projectionUG120_37_37_16_26_2 : pluckerChunk 120 37 37 16 157 26 19 cML_projectionUG120_37_37_16_26 rIL_projectionUG120_37_37_16_26 374 26 116 730405 24765141 = (1157117, 49407330) := by decide +kernel
private theorem projectionUG120_37_37_16_26_3 : pluckerChunk 120 37 37 16 157 26 19 cML_projectionUG120_37_37_16_26 rIL_projectionUG120_37_37_16_26 374 26 90 1157117 49407330 = (1331630, 63805706) := by decide +kernel
private theorem projectionUG120_37_37_16_26_4 : pluckerChunk 120 37 37 16 157 26 19 cML_projectionUG120_37_37_16_26 rIL_projectionUG120_37_37_16_26 374 26 64 1331630 63805706 = (1340630, 64745649) := by decide +kernel
private theorem projectionUG120_37_37_16_26_5 : pluckerChunk 120 37 37 16 157 26 19 cML_projectionUG120_37_37_16_26 rIL_projectionUG120_37_37_16_26 374 26 38 1340630 64745649 = (1340630, 64745649) := by decide +kernel
private theorem projectionUG120_37_37_16_26_6 : pluckerChunk 120 37 37 16 157 26 19 cML_projectionUG120_37_37_16_26 rIL_projectionUG120_37_37_16_26 374 26 12 1340630 64745649 = (1340630, 64745649) := by decide +kernel
private theorem projectionUG120_37_37_16_26_7 : pluckerChunk 120 37 37 16 157 26 19 cML_projectionUG120_37_37_16_26 rIL_projectionUG120_37_37_16_26 374 12 0 1340630 64745649 = (1340630, 64745649) := by decide +kernel
theorem projectionUG120_37_37_16_26 : pluckerUGFast 120 37 37 16 157 26 = (1340630, 64745649) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG120_37_37_16_26 root_projectionUG120_37_37_16_26 cm_projectionUG120_37_37_16_26 rl_projectionUG120_37_37_16_26
  rw [show 37 + 157 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, projectionUG120_37_37_16_26_0]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, projectionUG120_37_37_16_26_1]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, projectionUG120_37_37_16_26_2]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, projectionUG120_37_37_16_26_3]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, projectionUG120_37_37_16_26_4]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, projectionUG120_37_37_16_26_5]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, projectionUG120_37_37_16_26_6]
  exact projectionUG120_37_37_16_26_7
theorem projectionStats122_34_34_13 : triStatsFast 122 34 34 13 = (32648, 2260335, 701596) := by decide +kernel

private theorem projectionRank89_122_34_34_13_0 : triRankChunk 89 34 34 13 70 53 0 = 246757 := by decide +kernel
private theorem projectionRank89_122_34_34_13_1 : triRankChunk 89 34 34 13 53 0 246757 = 859754 := by decide +kernel
theorem projectionRank89_122_34_34_13 : triRankFastB 89 122 34 34 13 = 859754 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, projectionRank89_122_34_34_13_0]
  exact projectionRank89_122_34_34_13_1
private def cML_projectionUG122_34_34_13_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_projectionUG122_34_34_13_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297]
private theorem cMF_projectionUG122_34_34_13_2 : cFastB 34 34 13 156 34 34 = 308 := by decide +kernel
private theorem root_projectionUG122_34_34_13_2 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem cm_projectionUG122_34_34_13_2 : buildCMid 34 34 13 156 (nmin (122 + 1) 34) 0 = cML_projectionUG122_34_34_13_2 := by decide +kernel
private theorem rl_projectionUG122_34_34_13_2 : buildRInf 2 308 200 1 = rIL_projectionUG122_34_34_13_2 := by decide +kernel
private theorem projectionUG122_34_34_13_2_0 : pluckerChunk 122 34 34 13 156 2 17 cML_projectionUG122_34_34_13_2 rIL_projectionUG122_34_34_13_2 308 26 164 0 0 = (188237, 910979) := by decide +kernel
private theorem projectionUG122_34_34_13_2_1 : pluckerChunk 122 34 34 13 156 2 17 cML_projectionUG122_34_34_13_2 rIL_projectionUG122_34_34_13_2 308 26 138 188237 910979 = (907945, 8494943) := by decide +kernel
private theorem projectionUG122_34_34_13_2_2 : pluckerChunk 122 34 34 13 156 2 17 cML_projectionUG122_34_34_13_2 rIL_projectionUG122_34_34_13_2 308 26 112 907945 8494943 = (1502786, 26905558) := by decide +kernel
private theorem projectionUG122_34_34_13_2_3 : pluckerChunk 122 34 34 13 156 2 17 cML_projectionUG122_34_34_13_2 rIL_projectionUG122_34_34_13_2 308 26 86 1502786 26905558 = (1889796, 48756738) := by decide +kernel
private theorem projectionUG122_34_34_13_2_4 : pluckerChunk 122 34 34 13 156 2 17 cML_projectionUG122_34_34_13_2 rIL_projectionUG122_34_34_13_2 308 26 60 1889796 48756738 = (2069097, 63296891) := by decide +kernel
private theorem projectionUG122_34_34_13_2_5 : pluckerChunk 122 34 34 13 156 2 17 cML_projectionUG122_34_34_13_2 rIL_projectionUG122_34_34_13_2 308 26 34 2069097 63296891 = (2091332, 65568607) := by decide +kernel
private theorem projectionUG122_34_34_13_2_6 : pluckerChunk 122 34 34 13 156 2 17 cML_projectionUG122_34_34_13_2 rIL_projectionUG122_34_34_13_2 308 26 8 2091332 65568607 = (2091332, 65568607) := by decide +kernel
private theorem projectionUG122_34_34_13_2_7 : pluckerChunk 122 34 34 13 156 2 17 cML_projectionUG122_34_34_13_2 rIL_projectionUG122_34_34_13_2 308 8 0 2091332 65568607 = (2091332, 65568607) := by decide +kernel
theorem projectionUG122_34_34_13_2 : pluckerUGFast 122 34 34 13 156 2 = (2091332, 65568607) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG122_34_34_13_2 root_projectionUG122_34_34_13_2 cm_projectionUG122_34_34_13_2 rl_projectionUG122_34_34_13_2
  rw [show 34 + 156 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_2_0]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_2_1]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_2_2]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_2_3]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_2_4]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_2_5]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_2_6]
  exact projectionUG122_34_34_13_2_7
private def cML_projectionUG122_34_34_13_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_projectionUG122_34_34_13_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286]
private theorem cMF_projectionUG122_34_34_13_11 : cFastB 34 34 13 156 34 34 = 308 := by decide +kernel
private theorem root_projectionUG122_34_34_13_11 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem cm_projectionUG122_34_34_13_11 : buildCMid 34 34 13 156 (nmin (122 + 1) 34) 0 = cML_projectionUG122_34_34_13_11 := by decide +kernel
private theorem rl_projectionUG122_34_34_13_11 : buildRInf 11 308 200 1 = rIL_projectionUG122_34_34_13_11 := by decide +kernel
private theorem projectionUG122_34_34_13_11_0 : pluckerChunk 122 34 34 13 156 11 17 cML_projectionUG122_34_34_13_11 rIL_projectionUG122_34_34_13_11 308 26 164 0 0 = (172676, 2390156) := by decide +kernel
private theorem projectionUG122_34_34_13_11_1 : pluckerChunk 122 34 34 13 156 11 17 cML_projectionUG122_34_34_13_11 rIL_projectionUG122_34_34_13_11 308 26 138 172676 2390156 = (808798, 16060295) := by decide +kernel
private theorem projectionUG122_34_34_13_11_2 : pluckerChunk 122 34 34 13 156 11 17 cML_projectionUG122_34_34_13_11 rIL_projectionUG122_34_34_13_11 308 26 112 808798 16060295 = (1288992, 37830901) := by decide +kernel
private theorem projectionUG122_34_34_13_11_3 : pluckerChunk 122 34 34 13 156 11 17 cML_projectionUG122_34_34_13_11 rIL_projectionUG122_34_34_13_11 308 26 86 1288992 37830901 = (1560978, 57088139) := by decide +kernel
private theorem projectionUG122_34_34_13_11_4 : pluckerChunk 122 34 34 13 156 11 17 cML_projectionUG122_34_34_13_11 rIL_projectionUG122_34_34_13_11 308 26 60 1560978 57088139 = (1632775, 63839661) := by decide +kernel
private theorem projectionUG122_34_34_13_11_5 : pluckerChunk 122 34 34 13 156 11 17 cML_projectionUG122_34_34_13_11 rIL_projectionUG122_34_34_13_11 308 26 34 1632775 63839661 = (1632863, 63850052) := by decide +kernel
private theorem projectionUG122_34_34_13_11_6 : pluckerChunk 122 34 34 13 156 11 17 cML_projectionUG122_34_34_13_11 rIL_projectionUG122_34_34_13_11 308 26 8 1632863 63850052 = (1632863, 63850052) := by decide +kernel
private theorem projectionUG122_34_34_13_11_7 : pluckerChunk 122 34 34 13 156 11 17 cML_projectionUG122_34_34_13_11 rIL_projectionUG122_34_34_13_11 308 8 0 1632863 63850052 = (1632863, 63850052) := by decide +kernel
theorem projectionUG122_34_34_13_11 : pluckerUGFast 122 34 34 13 156 11 = (1632863, 63850052) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG122_34_34_13_11 root_projectionUG122_34_34_13_11 cm_projectionUG122_34_34_13_11 rl_projectionUG122_34_34_13_11
  rw [show 34 + 156 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_11_0]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_11_1]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_11_2]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_11_3]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_11_4]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_11_5]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_11_6]
  exact projectionUG122_34_34_13_11_7
private def cML_projectionUG122_34_34_13_20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_projectionUG122_34_34_13_20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300]
private theorem cMF_projectionUG122_34_34_13_20 : cFastB 34 34 13 156 34 34 = 308 := by decide +kernel
private theorem root_projectionUG122_34_34_13_20 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem cm_projectionUG122_34_34_13_20 : buildCMid 34 34 13 156 (nmin (122 + 1) 34) 0 = cML_projectionUG122_34_34_13_20 := by decide +kernel
private theorem rl_projectionUG122_34_34_13_20 : buildRInf 20 308 200 1 = rIL_projectionUG122_34_34_13_20 := by decide +kernel
private theorem projectionUG122_34_34_13_20_0 : pluckerChunk 122 34 34 13 156 20 17 cML_projectionUG122_34_34_13_20 rIL_projectionUG122_34_34_13_20 308 26 164 0 0 = (157115, 3589235) := by decide +kernel
private theorem projectionUG122_34_34_13_20_1 : pluckerChunk 122 34 34 13 156 20 17 cML_projectionUG122_34_34_13_20 rIL_projectionUG122_34_34_13_20 308 26 138 157115 3589235 = (723575, 20994772) := by decide +kernel
private theorem projectionUG122_34_34_13_20_2 : pluckerChunk 122 34 34 13 156 20 17 cML_projectionUG122_34_34_13_20 rIL_projectionUG122_34_34_13_20 308 26 112 723575 20994772 = (1128005, 43123086) := by decide +kernel
private theorem projectionUG122_34_34_13_20_3 : pluckerChunk 122 34 34 13 156 20 17 cML_projectionUG122_34_34_13_20 rIL_projectionUG122_34_34_13_20 308 26 86 1128005 43123086 = (1324228, 58798278) := by decide +kernel
private theorem projectionUG122_34_34_13_20_4 : pluckerChunk 122 34 34 13 156 20 17 cML_projectionUG122_34_34_13_20 rIL_projectionUG122_34_34_13_20 308 26 60 1324228 58798278 = (1348105, 61225045) := by decide +kernel
private theorem projectionUG122_34_34_13_20_5 : pluckerChunk 122 34 34 13 156 20 17 cML_projectionUG122_34_34_13_20 rIL_projectionUG122_34_34_13_20 308 26 34 1348105 61225045 = (1348105, 61225045) := by decide +kernel
private theorem projectionUG122_34_34_13_20_6 : pluckerChunk 122 34 34 13 156 20 17 cML_projectionUG122_34_34_13_20 rIL_projectionUG122_34_34_13_20 308 26 8 1348105 61225045 = (1348105, 61225045) := by decide +kernel
private theorem projectionUG122_34_34_13_20_7 : pluckerChunk 122 34 34 13 156 20 17 cML_projectionUG122_34_34_13_20 rIL_projectionUG122_34_34_13_20 308 8 0 1348105 61225045 = (1348105, 61225045) := by decide +kernel
theorem projectionUG122_34_34_13_20 : pluckerUGFast 122 34 34 13 156 20 = (1348105, 61225045) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG122_34_34_13_20 root_projectionUG122_34_34_13_20 cm_projectionUG122_34_34_13_20 rl_projectionUG122_34_34_13_20
  rw [show 34 + 156 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_20_0]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_20_1]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_20_2]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_20_3]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_20_4]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_20_5]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_20_6]
  exact projectionUG122_34_34_13_20_7
private def cML_projectionUG122_34_34_13_23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_projectionUG122_34_34_13_23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300]
private theorem cMF_projectionUG122_34_34_13_23 : cFastB 34 34 13 156 34 34 = 308 := by decide +kernel
private theorem root_projectionUG122_34_34_13_23 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem cm_projectionUG122_34_34_13_23 : buildCMid 34 34 13 156 (nmin (122 + 1) 34) 0 = cML_projectionUG122_34_34_13_23 := by decide +kernel
private theorem rl_projectionUG122_34_34_13_23 : buildRInf 23 308 200 1 = rIL_projectionUG122_34_34_13_23 := by decide +kernel
private theorem projectionUG122_34_34_13_23_0 : pluckerChunk 122 34 34 13 156 23 17 cML_projectionUG122_34_34_13_23 rIL_projectionUG122_34_34_13_23 308 26 164 0 0 = (151928, 3926684) := by decide +kernel
private theorem projectionUG122_34_34_13_23_1 : pluckerChunk 122 34 34 13 156 23 17 cML_projectionUG122_34_34_13_23 rIL_projectionUG122_34_34_13_23 308 26 138 151928 3926684 = (695876, 22264825) := by decide +kernel
private theorem projectionUG122_34_34_13_23_2 : pluckerChunk 122 34 34 13 156 23 17 cML_projectionUG122_34_34_13_23 rIL_projectionUG122_34_34_13_23 308 26 112 695876 22264825 = (1076282, 44201103) := by decide +kernel
private theorem projectionUG122_34_34_13_23_3 : pluckerChunk 122 34 34 13 156 23 17 cML_projectionUG122_34_34_13_23 rIL_projectionUG122_34_34_13_23 308 26 86 1076282 44201103 = (1248519, 58438075) := by decide +kernel
private theorem projectionUG122_34_34_13_23_4 : pluckerChunk 122 34 34 13 156 23 17 cML_projectionUG122_34_34_13_23 rIL_projectionUG122_34_34_13_23 308 26 60 1248519 58438075 = (1263115, 59959610) := by decide +kernel
private theorem projectionUG122_34_34_13_23_5 : pluckerChunk 122 34 34 13 156 23 17 cML_projectionUG122_34_34_13_23 rIL_projectionUG122_34_34_13_23 308 26 34 1263115 59959610 = (1263115, 59959610) := by decide +kernel
private theorem projectionUG122_34_34_13_23_6 : pluckerChunk 122 34 34 13 156 23 17 cML_projectionUG122_34_34_13_23 rIL_projectionUG122_34_34_13_23 308 26 8 1263115 59959610 = (1263115, 59959610) := by decide +kernel
private theorem projectionUG122_34_34_13_23_7 : pluckerChunk 122 34 34 13 156 23 17 cML_projectionUG122_34_34_13_23 rIL_projectionUG122_34_34_13_23 308 8 0 1263115 59959610 = (1263115, 59959610) := by decide +kernel
theorem projectionUG122_34_34_13_23 : pluckerUGFast 122 34 34 13 156 23 = (1263115, 59959610) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG122_34_34_13_23 root_projectionUG122_34_34_13_23 cm_projectionUG122_34_34_13_23 rl_projectionUG122_34_34_13_23
  rw [show 34 + 156 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_23_0]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_23_1]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_23_2]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_23_3]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_23_4]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_23_5]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_34_34_13_23_6]
  exact projectionUG122_34_34_13_23_7
theorem projectionStats122_35_35_12 : triStatsFast 122 35 35 12 = (32916, 2286232, 715806) := by decide +kernel

private theorem projectionRank89_122_35_35_12_0 : triRankChunk 89 35 35 12 70 53 0 = 252797 := by decide +kernel
private theorem projectionRank89_122_35_35_12_1 : triRankChunk 89 35 35 12 53 0 252797 = 863329 := by decide +kernel
theorem projectionRank89_122_35_35_12 : triRankFastB 89 122 35 35 12 = 863329 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, projectionRank89_122_35_35_12_0]
  exact projectionRank89_122_35_35_12_1
private def cML_projectionUG122_35_35_12_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_projectionUG122_35_35_12_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296]
private theorem cMF_projectionUG122_35_35_12_7 : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_projectionUG122_35_35_12_7 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_projectionUG122_35_35_12_7 : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_projectionUG122_35_35_12_7 := by decide +kernel
private theorem rl_projectionUG122_35_35_12_7 : buildRInf 7 312 200 1 = rIL_projectionUG122_35_35_12_7 := by decide +kernel
private theorem projectionUG122_35_35_12_7_0 : pluckerChunk 122 35 35 12 157 7 17 cML_projectionUG122_35_35_12_7 rIL_projectionUG122_35_35_12_7 312 26 166 0 0 = (179592, 1767324) := by decide +kernel
private theorem projectionUG122_35_35_12_7_1 : pluckerChunk 122 35 35 12 157 7 17 cML_projectionUG122_35_35_12_7 rIL_projectionUG122_35_35_12_7 312 26 140 179592 1767324 = (851636, 13004620) := by decide +kernel
private theorem projectionUG122_35_35_12_7_2 : pluckerChunk 122 35 35 12 157 7 17 cML_projectionUG122_35_35_12_7 rIL_projectionUG122_35_35_12_7 312 26 114 851636 13004620 = (1381568, 33932072) := by decide +kernel
private theorem projectionUG122_35_35_12_7_3 : pluckerChunk 122 35 35 12 157 7 17 cML_projectionUG122_35_35_12_7 rIL_projectionUG122_35_35_12_7 312 26 88 1381568 33932072 = (1700588, 54681060) := by decide +kernel
private theorem projectionUG122_35_35_12_7_4 : pluckerChunk 122 35 35 12 157 7 17 cML_projectionUG122_35_35_12_7 rIL_projectionUG122_35_35_12_7 312 26 62 1700588 54681060 = (1811734, 64587056) := by decide +kernel
private theorem projectionUG122_35_35_12_7_5 : pluckerChunk 122 35 35 12 157 7 17 cML_projectionUG122_35_35_12_7 rIL_projectionUG122_35_35_12_7 312 26 36 1811734 64587056 = (1814654, 64910491) := by decide +kernel
private theorem projectionUG122_35_35_12_7_6 : pluckerChunk 122 35 35 12 157 7 17 cML_projectionUG122_35_35_12_7 rIL_projectionUG122_35_35_12_7 312 26 10 1814654 64910491 = (1814654, 64910491) := by decide +kernel
private theorem projectionUG122_35_35_12_7_7 : pluckerChunk 122 35 35 12 157 7 17 cML_projectionUG122_35_35_12_7 rIL_projectionUG122_35_35_12_7 312 10 0 1814654 64910491 = (1814654, 64910491) := by decide +kernel
theorem projectionUG122_35_35_12_7 : pluckerUGFast 122 35 35 12 157 7 = (1814654, 64910491) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG122_35_35_12_7 root_projectionUG122_35_35_12_7 cm_projectionUG122_35_35_12_7 rl_projectionUG122_35_35_12_7
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_7_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_7_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_7_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_7_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_7_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_7_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_7_6]
  exact projectionUG122_35_35_12_7_7
private def cML_projectionUG122_35_35_12_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_projectionUG122_35_35_12_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306]
private theorem cMF_projectionUG122_35_35_12_9 : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_projectionUG122_35_35_12_9 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_projectionUG122_35_35_12_9 : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_projectionUG122_35_35_12_9 := by decide +kernel
private theorem rl_projectionUG122_35_35_12_9 : buildRInf 9 312 200 1 = rIL_projectionUG122_35_35_12_9 := by decide +kernel
private theorem projectionUG122_35_35_12_9_0 : pluckerChunk 122 35 35 12 157 9 17 cML_projectionUG122_35_35_12_9 rIL_projectionUG122_35_35_12_9 312 26 166 0 0 = (176134, 2085656) := by decide +kernel
private theorem projectionUG122_35_35_12_9_1 : pluckerChunk 122 35 35 12 157 9 17 cML_projectionUG122_35_35_12_9 rIL_projectionUG122_35_35_12_9 312 26 140 176134 2085656 = (830558, 14539586) := by decide +kernel
private theorem projectionUG122_35_35_12_9_2 : pluckerChunk 122 35 35 12 157 9 17 cML_projectionUG122_35_35_12_9 rIL_projectionUG122_35_35_12_9 312 26 114 830558 14539586 = (1338000, 35994812) := by decide +kernel
private theorem projectionUG122_35_35_12_9_3 : pluckerChunk 122 35 35 12 157 9 17 cML_projectionUG122_35_35_12_9 rIL_projectionUG122_35_35_12_9 312 26 88 1338000 35994812 = (1634530, 56102094) := by decide +kernel
private theorem projectionUG122_35_35_12_9_4 : pluckerChunk 122 35 35 12 157 9 17 cML_projectionUG122_35_35_12_9 rIL_projectionUG122_35_35_12_9 312 26 62 1634530 56102094 = (1725242, 64409275) := by decide +kernel
private theorem projectionUG122_35_35_12_9_5 : pluckerChunk 122 35 35 12 157 9 17 cML_projectionUG122_35_35_12_9 rIL_projectionUG122_35_35_12_9 312 26 36 1725242 64409275 = (1726079, 64504824) := by decide +kernel
private theorem projectionUG122_35_35_12_9_6 : pluckerChunk 122 35 35 12 157 9 17 cML_projectionUG122_35_35_12_9 rIL_projectionUG122_35_35_12_9 312 26 10 1726079 64504824 = (1726079, 64504824) := by decide +kernel
private theorem projectionUG122_35_35_12_9_7 : pluckerChunk 122 35 35 12 157 9 17 cML_projectionUG122_35_35_12_9 rIL_projectionUG122_35_35_12_9 312 10 0 1726079 64504824 = (1726079, 64504824) := by decide +kernel
theorem projectionUG122_35_35_12_9 : pluckerUGFast 122 35 35 12 157 9 = (1726079, 64504824) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG122_35_35_12_9 root_projectionUG122_35_35_12_9 cm_projectionUG122_35_35_12_9 rl_projectionUG122_35_35_12_9
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_9_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_9_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_9_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_9_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_9_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_9_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_9_6]
  exact projectionUG122_35_35_12_9_7
private def cML_projectionUG122_35_35_12_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_projectionUG122_35_35_12_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem cMF_projectionUG122_35_35_12_12 : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_projectionUG122_35_35_12_12 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_projectionUG122_35_35_12_12 : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_projectionUG122_35_35_12_12 := by decide +kernel
private theorem rl_projectionUG122_35_35_12_12 : buildRInf 12 312 200 1 = rIL_projectionUG122_35_35_12_12 := by decide +kernel
private theorem projectionUG122_35_35_12_12_0 : pluckerChunk 122 35 35 12 157 12 17 cML_projectionUG122_35_35_12_12 rIL_projectionUG122_35_35_12_12 312 26 166 0 0 = (170947, 2537219) := by decide +kernel
private theorem projectionUG122_35_35_12_12_1 : pluckerChunk 122 35 35 12 157 12 17 cML_projectionUG122_35_35_12_12 rIL_projectionUG122_35_35_12_12 312 26 140 170947 2537219 = (800363, 16587923) := by decide +kernel
private theorem projectionUG122_35_35_12_12_2 : pluckerChunk 122 35 35 12 157 12 17 cML_projectionUG122_35_35_12_12 rIL_projectionUG122_35_35_12_12 312 26 114 800363 16587923 = (1278295, 38538033) := by decide +kernel
private theorem projectionUG122_35_35_12_12_3 : pluckerChunk 122 35 35 12 157 12 17 cML_projectionUG122_35_35_12_12 rIL_projectionUG122_35_35_12_12 312 26 88 1278295 38538033 = (1545315, 57605679) := by decide +kernel
private theorem projectionUG122_35_35_12_12_4 : pluckerChunk 122 35 35 12 157 12 17 cML_projectionUG122_35_35_12_12 rIL_projectionUG122_35_35_12_12 312 26 62 1545315 57605679 = (1611297, 63847003) := by decide +kernel
private theorem projectionUG122_35_35_12_12_5 : pluckerChunk 122 35 35 12 157 12 17 cML_projectionUG122_35_35_12_12 rIL_projectionUG122_35_35_12_12 312 26 36 1611297 63847003 = (1611314, 63849041) := by decide +kernel
private theorem projectionUG122_35_35_12_12_6 : pluckerChunk 122 35 35 12 157 12 17 cML_projectionUG122_35_35_12_12 rIL_projectionUG122_35_35_12_12 312 26 10 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem projectionUG122_35_35_12_12_7 : pluckerChunk 122 35 35 12 157 12 17 cML_projectionUG122_35_35_12_12 rIL_projectionUG122_35_35_12_12 312 10 0 1611314 63849041 = (1611314, 63849041) := by decide +kernel
theorem projectionUG122_35_35_12_12 : pluckerUGFast 122 35 35 12 157 12 = (1611314, 63849041) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG122_35_35_12_12 root_projectionUG122_35_35_12_12 cm_projectionUG122_35_35_12_12 rl_projectionUG122_35_35_12_12
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_12_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_12_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_12_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_12_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_12_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_12_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_12_6]
  exact projectionUG122_35_35_12_12_7
private def cML_projectionUG122_35_35_12_17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_projectionUG122_35_35_12_17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297]
private theorem cMF_projectionUG122_35_35_12_17 : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_projectionUG122_35_35_12_17 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_projectionUG122_35_35_12_17 : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_projectionUG122_35_35_12_17 := by decide +kernel
private theorem rl_projectionUG122_35_35_12_17 : buildRInf 17 312 200 1 = rIL_projectionUG122_35_35_12_17 := by decide +kernel
private theorem projectionUG122_35_35_12_17_0 : pluckerChunk 122 35 35 12 157 17 17 cML_projectionUG122_35_35_12_17 rIL_projectionUG122_35_35_12_17 312 26 166 0 0 = (162302, 3220664) := by decide +kernel
private theorem projectionUG122_35_35_12_17_1 : pluckerChunk 122 35 35 12 157 17 17 cML_projectionUG122_35_35_12_17 rIL_projectionUG122_35_35_12_17 312 26 140 162302 3220664 = (752717, 19445342) := by decide +kernel
private theorem projectionUG122_35_35_12_17_2 : pluckerChunk 122 35 35 12 157 17 17 cML_projectionUG122_35_35_12_17 rIL_projectionUG122_35_35_12_17 312 26 114 752717 19445342 = (1187567, 41710260) := by decide +kernel
private theorem projectionUG122_35_35_12_17_3 : pluckerChunk 122 35 35 12 157 17 17 cML_projectionUG122_35_35_12_17 rIL_projectionUG122_35_35_12_17 312 26 88 1187567 41710260 = (1411505, 58852444) := by decide +kernel
private theorem projectionUG122_35_35_12_17_4 : pluckerChunk 122 35 35 12 157 17 17 cML_projectionUG122_35_35_12_17 rIL_projectionUG122_35_35_12_17 312 26 62 1411505 58852444 = (1448405, 62499747) := by decide +kernel
private theorem projectionUG122_35_35_12_17_5 : pluckerChunk 122 35 35 12 157 17 17 cML_projectionUG122_35_35_12_17 rIL_projectionUG122_35_35_12_17 312 26 36 1448405 62499747 = (1448405, 62499747) := by decide +kernel
private theorem projectionUG122_35_35_12_17_6 : pluckerChunk 122 35 35 12 157 17 17 cML_projectionUG122_35_35_12_17 rIL_projectionUG122_35_35_12_17 312 26 10 1448405 62499747 = (1448405, 62499747) := by decide +kernel
private theorem projectionUG122_35_35_12_17_7 : pluckerChunk 122 35 35 12 157 17 17 cML_projectionUG122_35_35_12_17 rIL_projectionUG122_35_35_12_17 312 10 0 1448405 62499747 = (1448405, 62499747) := by decide +kernel
theorem projectionUG122_35_35_12_17 : pluckerUGFast 122 35 35 12 157 17 = (1448405, 62499747) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG122_35_35_12_17 root_projectionUG122_35_35_12_17 cm_projectionUG122_35_35_12_17 rl_projectionUG122_35_35_12_17
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_17_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_17_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_17_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_17_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_17_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_17_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG122_35_35_12_17_6]
  exact projectionUG122_35_35_12_17_7

end Koala7000.MiddleBanks
