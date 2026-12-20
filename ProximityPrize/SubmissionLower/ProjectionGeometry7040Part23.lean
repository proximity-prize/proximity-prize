import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part22
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats137_40_40_14 : triStatsFast 137 40 40 14 = (47790, 3735450, 1192120) := by decide +kernel

private theorem projectionRank100_137_40_40_14_0 : triRankChunk 100 40 40 14 70 68 0 = 288911 := by decide +kernel
private theorem projectionRank100_137_40_40_14_1 : triRankChunk 100 40 40 14 68 0 288911 = 1403441 := by decide +kernel
theorem projectionRank100_137_40_40_14 : triRankFastB 100 137 40 40 14 = 1403441 := by
  apply triRankFastB_of_chunk
  rw [show 137 + 1 = 70 + 68 by decide, triRankChunk_add, Nat.zero_add, projectionRank100_137_40_40_14_0]
  exact projectionRank100_137_40_40_14_1
private def cML_projectionUG137_40_40_14_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 300, 314, 327, 339, 350, 360, 369, 377, 384, 390, 395, 399, 402, 404]
private def rIL_projectionUG137_40_40_14_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394]
private theorem cMF_projectionUG137_40_40_14_9 : cFastB 40 40 14 177 40 40 = 405 := by decide +kernel
private theorem root_projectionUG137_40_40_14_9 : Nat.sqrt 405 = 20 := by decide +kernel
private theorem cm_projectionUG137_40_40_14_9 : buildCMid 40 40 14 177 (nmin (137 + 1) 40) 0 = cML_projectionUG137_40_40_14_9 := by decide +kernel
private theorem rl_projectionUG137_40_40_14_9 : buildRInf 9 405 200 1 = rIL_projectionUG137_40_40_14_9 := by decide +kernel
private theorem projectionUG137_40_40_14_9_0 : pluckerChunk 137 40 40 14 177 9 20 cML_projectionUG137_40_40_14_9 rIL_projectionUG137_40_40_14_9 405 26 191 0 0 = (202069, 2392046) := by decide +kernel
private theorem projectionUG137_40_40_14_9_1 : pluckerChunk 137 40 40 14 177 9 20 cML_projectionUG137_40_40_14_9 rIL_projectionUG137_40_40_14_9 405 26 165 202069 2392046 = (1121045, 17925305) := by decide +kernel
private theorem projectionUG137_40_40_14_9_2 : pluckerChunk 137 40 40 14 177 9 20 cML_projectionUG137_40_40_14_9 rIL_projectionUG137_40_40_14_9 405 26 139 1121045 17925305 = (1963912, 49500134) := by decide +kernel
private theorem projectionUG137_40_40_14_9_3 : pluckerChunk 137 40 40 14 177 9 20 cML_projectionUG137_40_40_14_9 rIL_projectionUG137_40_40_14_9 405 26 113 1963912 49500134 = (2533065, 85478245) := by decide +kernel
private theorem projectionUG137_40_40_14_9_4 : pluckerChunk 137 40 40 14 177 9 20 cML_projectionUG137_40_40_14_9 rIL_projectionUG137_40_40_14_9 405 26 87 2533065 85478245 = (2828439, 111628039) := by decide +kernel
private theorem projectionUG137_40_40_14_9_5 : pluckerChunk 137 40 40 14 177 9 20 cML_projectionUG137_40_40_14_9 rIL_projectionUG137_40_40_14_9 405 26 61 2828439 111628039 = (2883602, 117770348) := by decide +kernel
private theorem projectionUG137_40_40_14_9_6 : pluckerChunk 137 40 40 14 177 9 20 cML_projectionUG137_40_40_14_9 rIL_projectionUG137_40_40_14_9 405 26 35 2883602 117770348 = (2883602, 117770348) := by decide +kernel
private theorem projectionUG137_40_40_14_9_7 : pluckerChunk 137 40 40 14 177 9 20 cML_projectionUG137_40_40_14_9 rIL_projectionUG137_40_40_14_9 405 26 9 2883602 117770348 = (2883602, 117770348) := by decide +kernel
private theorem projectionUG137_40_40_14_9_8 : pluckerChunk 137 40 40 14 177 9 20 cML_projectionUG137_40_40_14_9 rIL_projectionUG137_40_40_14_9 405 9 0 2883602 117770348 = (2883602, 117770348) := by decide +kernel
theorem projectionUG137_40_40_14_9 : pluckerUGFast 137 40 40 14 177 9 = (2883602, 117770348) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG137_40_40_14_9 root_projectionUG137_40_40_14_9 cm_projectionUG137_40_40_14_9 rl_projectionUG137_40_40_14_9
  rw [show 40 + 177 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_9_0]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_9_1]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_9_2]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_9_3]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_9_4]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_9_5]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_9_6]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_9_7]
  exact projectionUG137_40_40_14_9_8
private def cML_projectionUG137_40_40_14_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 300, 314, 327, 339, 350, 360, 369, 377, 384, 390, 395, 399, 402, 404]
private def rIL_projectionUG137_40_40_14_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402]
private theorem cMF_projectionUG137_40_40_14_11 : cFastB 40 40 14 177 40 40 = 405 := by decide +kernel
private theorem root_projectionUG137_40_40_14_11 : Nat.sqrt 405 = 20 := by decide +kernel
private theorem cm_projectionUG137_40_40_14_11 : buildCMid 40 40 14 177 (nmin (137 + 1) 40) 0 = cML_projectionUG137_40_40_14_11 := by decide +kernel
private theorem rl_projectionUG137_40_40_14_11 : buildRInf 11 405 200 1 = rIL_projectionUG137_40_40_14_11 := by decide +kernel
private theorem projectionUG137_40_40_14_11_0 : pluckerChunk 137 40 40 14 177 11 20 cML_projectionUG137_40_40_14_11 rIL_projectionUG137_40_40_14_11 405 26 191 0 0 = (198611, 2748416) := by decide +kernel
private theorem projectionUG137_40_40_14_11_1 : pluckerChunk 137 40 40 14 177 11 20 cML_projectionUG137_40_40_14_11 rIL_projectionUG137_40_40_14_11 405 26 165 198611 2748416 = (1098181, 19891603) := by decide +kernel
private theorem projectionUG137_40_40_14_11_2 : pluckerChunk 137 40 40 14 177 11 20 cML_projectionUG137_40_40_14_11 rIL_projectionUG137_40_40_14_11 405 26 139 1098181 19891603 = (1913107, 52599578) := by decide +kernel
private theorem projectionUG137_40_40_14_11_3 : pluckerChunk 137 40 40 14 177 11 20 cML_projectionUG137_40_40_14_11 rIL_projectionUG137_40_40_14_11 405 26 113 1913107 52599578 = (2454258, 88259293) := by decide +kernel
private theorem projectionUG137_40_40_14_11_4 : pluckerChunk 137 40 40 14 177 11 20 cML_projectionUG137_40_40_14_11 rIL_projectionUG137_40_40_14_11 405 26 87 2454258 88259293 = (2721645, 112635774) := by decide +kernel
private theorem projectionUG137_40_40_14_11_5 : pluckerChunk 137 40 40 14 177 11 20 cML_projectionUG137_40_40_14_11 rIL_projectionUG137_40_40_14_11 405 26 61 2721645 112635774 = (2760767, 117083873) := by decide +kernel
private theorem projectionUG137_40_40_14_11_6 : pluckerChunk 137 40 40 14 177 11 20 cML_projectionUG137_40_40_14_11 rIL_projectionUG137_40_40_14_11 405 26 35 2760767 117083873 = (2760767, 117083873) := by decide +kernel
private theorem projectionUG137_40_40_14_11_7 : pluckerChunk 137 40 40 14 177 11 20 cML_projectionUG137_40_40_14_11 rIL_projectionUG137_40_40_14_11 405 26 9 2760767 117083873 = (2760767, 117083873) := by decide +kernel
private theorem projectionUG137_40_40_14_11_8 : pluckerChunk 137 40 40 14 177 11 20 cML_projectionUG137_40_40_14_11 rIL_projectionUG137_40_40_14_11 405 9 0 2760767 117083873 = (2760767, 117083873) := by decide +kernel
theorem projectionUG137_40_40_14_11 : pluckerUGFast 137 40 40 14 177 11 = (2760767, 117083873) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG137_40_40_14_11 root_projectionUG137_40_40_14_11 cm_projectionUG137_40_40_14_11 rl_projectionUG137_40_40_14_11
  rw [show 40 + 177 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_11_0]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_11_1]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_11_2]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_11_3]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_11_4]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_11_5]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_11_6]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_11_7]
  exact projectionUG137_40_40_14_11_8
private def cML_projectionUG137_40_40_14_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 300, 314, 327, 339, 350, 360, 369, 377, 384, 390, 395, 399, 402, 404]
private def rIL_projectionUG137_40_40_14_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387]
private theorem cMF_projectionUG137_40_40_14_14 : cFastB 40 40 14 177 40 40 = 405 := by decide +kernel
private theorem root_projectionUG137_40_40_14_14 : Nat.sqrt 405 = 20 := by decide +kernel
private theorem cm_projectionUG137_40_40_14_14 : buildCMid 40 40 14 177 (nmin (137 + 1) 40) 0 = cML_projectionUG137_40_40_14_14 := by decide +kernel
private theorem rl_projectionUG137_40_40_14_14 : buildRInf 14 405 200 1 = rIL_projectionUG137_40_40_14_14 := by decide +kernel
private theorem projectionUG137_40_40_14_14_0 : pluckerChunk 137 40 40 14 177 14 20 cML_projectionUG137_40_40_14_14 rIL_projectionUG137_40_40_14_14 405 26 191 0 0 = (193424, 3257036) := by decide +kernel
private theorem projectionUG137_40_40_14_14_1 : pluckerChunk 137 40 40 14 177 14 20 cML_projectionUG137_40_40_14_14 rIL_projectionUG137_40_40_14_14 405 26 165 193424 3257036 = (1064525, 22615759) := by decide +kernel
private theorem projectionUG137_40_40_14_14_2 : pluckerChunk 137 40 40 14 177 14 20 cML_projectionUG137_40_40_14_14 rIL_projectionUG137_40_40_14_14 405 26 139 1064525 22615759 = (1841912, 56600242) := by decide +kernel
private theorem projectionUG137_40_40_14_14_3 : pluckerChunk 137 40 40 14 177 14 20 cML_projectionUG137_40_40_14_14 rIL_projectionUG137_40_40_14_14 405 26 113 1841912 56600242 = (2345519, 91584529) := by decide +kernel
private theorem projectionUG137_40_40_14_14_4 : pluckerChunk 137 40 40 14 177 14 20 cML_projectionUG137_40_40_14_14 rIL_projectionUG137_40_40_14_14 405 26 87 2345519 91584529 = (2575496, 113346267) := by decide +kernel
private theorem projectionUG137_40_40_14_14_5 : pluckerChunk 137 40 40 14 177 14 20 cML_projectionUG137_40_40_14_14 rIL_projectionUG137_40_40_14_14 405 26 61 2575496 113346267 = (2597996, 115978546) := by decide +kernel
private theorem projectionUG137_40_40_14_14_6 : pluckerChunk 137 40 40 14 177 14 20 cML_projectionUG137_40_40_14_14 rIL_projectionUG137_40_40_14_14 405 26 35 2597996 115978546 = (2597996, 115978546) := by decide +kernel
private theorem projectionUG137_40_40_14_14_7 : pluckerChunk 137 40 40 14 177 14 20 cML_projectionUG137_40_40_14_14 rIL_projectionUG137_40_40_14_14 405 26 9 2597996 115978546 = (2597996, 115978546) := by decide +kernel
private theorem projectionUG137_40_40_14_14_8 : pluckerChunk 137 40 40 14 177 14 20 cML_projectionUG137_40_40_14_14 rIL_projectionUG137_40_40_14_14 405 9 0 2597996 115978546 = (2597996, 115978546) := by decide +kernel
theorem projectionUG137_40_40_14_14 : pluckerUGFast 137 40 40 14 177 14 = (2597996, 115978546) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG137_40_40_14_14 root_projectionUG137_40_40_14_14 cm_projectionUG137_40_40_14_14 rl_projectionUG137_40_40_14_14
  rw [show 40 + 177 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_14_0]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_14_1]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_14_2]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_14_3]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_14_4]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_14_5]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_14_6]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, projectionUG137_40_40_14_14_7]
  exact projectionUG137_40_40_14_14_8
theorem projectionStats138_41_41_17 : triStatsFast 138 41 41 17 = (53325, 4208250, 1396086) := by decide +kernel

private theorem projectionRank101_138_41_41_17_0 : triRankChunk 101 41 41 17 70 69 0 = 323960 := by decide +kernel
private theorem projectionRank101_138_41_41_17_1 : triRankChunk 101 41 41 17 69 0 323960 = 1580444 := by decide +kernel
theorem projectionRank101_138_41_41_17 : triRankFastB 101 138 41 41 17 = 1580444 := by
  apply triRankFastB_of_chunk
  rw [show 138 + 1 = 70 + 69 by decide, triRankChunk_add, Nat.zero_add, projectionRank101_138_41_41_17_0]
  exact projectionRank101_138_41_41_17_1
private def cML_projectionUG138_41_41_17_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_projectionUG138_41_41_17_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445]
private theorem cMF_projectionUG138_41_41_17_7 : cFastB 41 41 17 179 41 41 = 450 := by decide +kernel
private theorem root_projectionUG138_41_41_17_7 : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_projectionUG138_41_41_17_7 : buildCMid 41 41 17 179 (nmin (138 + 1) 41) 0 = cML_projectionUG138_41_41_17_7 := by decide +kernel
private theorem rl_projectionUG138_41_41_17_7 : buildRInf 7 450 200 1 = rIL_projectionUG138_41_41_17_7 := by decide +kernel
private theorem projectionUG138_41_41_17_7_0 : pluckerChunk 138 41 41 17 179 7 21 cML_projectionUG138_41_41_17_7 rIL_projectionUG138_41_41_17_7 450 26 194 0 0 = (207256, 2038812) := by decide +kernel
private theorem projectionUG138_41_41_17_7_1 : pluckerChunk 138 41 41 17 179 7 21 cML_projectionUG138_41_41_17_7 rIL_projectionUG138_41_41_17_7 450 26 168 207256 2038812 = (1225289, 16344358) := by decide +kernel
private theorem projectionUG138_41_41_17_7_2 : pluckerChunk 138 41 41 17 179 7 21 cML_projectionUG138_41_41_17_7 rIL_projectionUG138_41_41_17_7 450 26 142 1225289 16344358 = (2221689, 49027106) := by decide +kernel
private theorem projectionUG138_41_41_17_7_3 : pluckerChunk 138 41 41 17 179 7 21 cML_projectionUG138_41_41_17_7 rIL_projectionUG138_41_41_17_7 450 26 116 2221689 49027106 = (2914823, 89538603) := by decide +kernel
private theorem projectionUG138_41_41_17_7_4 : pluckerChunk 138 41 41 17 179 7 21 cML_projectionUG138_41_41_17_7 rIL_projectionUG138_41_41_17_7 450 26 90 2914823 89538603 = (3303757, 122136168) := by decide +kernel
private theorem projectionUG138_41_41_17_7_5 : pluckerChunk 138 41 41 17 179 7 21 cML_projectionUG138_41_41_17_7 rIL_projectionUG138_41_41_17_7 450 26 64 3303757 122136168 = (3409029, 133428772) := by decide +kernel
private theorem projectionUG138_41_41_17_7_6 : pluckerChunk 138 41 41 17 179 7 21 cML_projectionUG138_41_41_17_7 rIL_projectionUG138_41_41_17_7 450 26 38 3409029 133428772 = (3409915, 133543946) := by decide +kernel
private theorem projectionUG138_41_41_17_7_7 : pluckerChunk 138 41 41 17 179 7 21 cML_projectionUG138_41_41_17_7 rIL_projectionUG138_41_41_17_7 450 26 12 3409915 133543946 = (3409915, 133543946) := by decide +kernel
private theorem projectionUG138_41_41_17_7_8 : pluckerChunk 138 41 41 17 179 7 21 cML_projectionUG138_41_41_17_7 rIL_projectionUG138_41_41_17_7 450 12 0 3409915 133543946 = (3409915, 133543946) := by decide +kernel
theorem projectionUG138_41_41_17_7 : pluckerUGFast 138 41 41 17 179 7 = (3409915, 133543946) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG138_41_41_17_7 root_projectionUG138_41_41_17_7 cm_projectionUG138_41_41_17_7 rl_projectionUG138_41_41_17_7
  rw [show 41 + 179 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_7_0]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_7_1]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_7_2]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_7_3]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_7_4]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_7_5]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_7_6]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_7_7]
  exact projectionUG138_41_41_17_7_8
private def cML_projectionUG138_41_41_17_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_projectionUG138_41_41_17_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427]
private theorem cMF_projectionUG138_41_41_17_11 : cFastB 41 41 17 179 41 41 = 450 := by decide +kernel
private theorem root_projectionUG138_41_41_17_11 : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_projectionUG138_41_41_17_11 : buildCMid 41 41 17 179 (nmin (138 + 1) 41) 0 = cML_projectionUG138_41_41_17_11 := by decide +kernel
private theorem rl_projectionUG138_41_41_17_11 : buildRInf 11 450 200 1 = rIL_projectionUG138_41_41_17_11 := by decide +kernel
private theorem projectionUG138_41_41_17_11_0 : pluckerChunk 138 41 41 17 179 11 21 cML_projectionUG138_41_41_17_11 rIL_projectionUG138_41_41_17_11 450 26 194 0 0 = (200340, 2772300) := by decide +kernel
private theorem projectionUG138_41_41_17_11_1 : pluckerChunk 138 41 41 17 179 11 21 cML_projectionUG138_41_41_17_11 rIL_projectionUG138_41_41_17_11 450 26 168 200340 2772300 = (1176786, 20705140) := by decide +kernel
private theorem projectionUG138_41_41_17_11_2 : pluckerChunk 138 41 41 17 179 11 21 cML_projectionUG138_41_41_17_11 rIL_projectionUG138_41_41_17_11 450 26 142 1176786 20705140 = (2106355, 56537717) := by decide +kernel
private theorem projectionUG138_41_41_17_11_3 : pluckerChunk 138 41 41 17 179 11 21 cML_projectionUG138_41_41_17_11 rIL_projectionUG138_41_41_17_11 450 26 116 2106355 56537717 = (2731759, 96750240) := by decide +kernel
private theorem projectionUG138_41_41_17_11_4 : pluckerChunk 138 41 41 17 179 11 21 cML_projectionUG138_41_41_17_11 rIL_projectionUG138_41_41_17_11 450 26 90 2731759 96750240 = (3052968, 125527265) := by decide +kernel
private theorem projectionUG138_41_41_17_11_5 : pluckerChunk 138 41 41 17 179 11 21 cML_projectionUG138_41_41_17_11 rIL_projectionUG138_41_41_17_11 450 26 64 3052968 125527265 = (3110294, 131965414) := by decide +kernel
private theorem projectionUG138_41_41_17_11_6 : pluckerChunk 138 41 41 17 179 11 21 cML_projectionUG138_41_41_17_11 rIL_projectionUG138_41_41_17_11 450 26 38 3110294 131965414 = (3110294, 131965414) := by decide +kernel
private theorem projectionUG138_41_41_17_11_7 : pluckerChunk 138 41 41 17 179 11 21 cML_projectionUG138_41_41_17_11 rIL_projectionUG138_41_41_17_11 450 26 12 3110294 131965414 = (3110294, 131965414) := by decide +kernel
private theorem projectionUG138_41_41_17_11_8 : pluckerChunk 138 41 41 17 179 11 21 cML_projectionUG138_41_41_17_11 rIL_projectionUG138_41_41_17_11 450 12 0 3110294 131965414 = (3110294, 131965414) := by decide +kernel
theorem projectionUG138_41_41_17_11 : pluckerUGFast 138 41 41 17 179 11 = (3110294, 131965414) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG138_41_41_17_11 root_projectionUG138_41_41_17_11 cm_projectionUG138_41_41_17_11 rl_projectionUG138_41_41_17_11
  rw [show 41 + 179 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_11_0]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_11_1]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_11_2]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_11_3]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_11_4]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_11_5]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_11_6]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_11_7]
  exact projectionUG138_41_41_17_11_8
private def cML_projectionUG138_41_41_17_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_projectionUG138_41_41_17_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429]
private theorem cMF_projectionUG138_41_41_17_13 : cFastB 41 41 17 179 41 41 = 450 := by decide +kernel
private theorem root_projectionUG138_41_41_17_13 : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_projectionUG138_41_41_17_13 : buildCMid 41 41 17 179 (nmin (138 + 1) 41) 0 = cML_projectionUG138_41_41_17_13 := by decide +kernel
private theorem rl_projectionUG138_41_41_17_13 : buildRInf 13 450 200 1 = rIL_projectionUG138_41_41_17_13 := by decide +kernel
private theorem projectionUG138_41_41_17_13_0 : pluckerChunk 138 41 41 17 179 13 21 cML_projectionUG138_41_41_17_13 rIL_projectionUG138_41_41_17_13 450 26 194 0 0 = (196882, 3118296) := by decide +kernel
private theorem projectionUG138_41_41_17_13_1 : pluckerChunk 138 41 41 17 179 13 21 cML_projectionUG138_41_41_17_13 rIL_projectionUG138_41_41_17_13 450 26 168 196882 3118296 = (1152977, 22698964) := by decide +kernel
private theorem projectionUG138_41_41_17_13_2 : pluckerChunk 138 41 41 17 179 13 21 cML_projectionUG138_41_41_17_13 rIL_projectionUG138_41_41_17_13 450 26 142 1152977 22698964 = (2053486, 59662908) := by decide +kernel
private theorem projectionUG138_41_41_17_13_3 : pluckerChunk 138 41 41 17 179 13 21 cML_projectionUG138_41_41_17_13 rIL_projectionUG138_41_41_17_13 450 26 116 2053486 59662908 = (2649796, 99496403) := by decide +kernel
private theorem projectionUG138_41_41_17_13_4 : pluckerChunk 138 41 41 17 179 13 21 cML_projectionUG138_41_41_17_13 rIL_projectionUG138_41_41_17_13 450 26 90 2649796 99496403 = (2941945, 126384499) := by decide +kernel
private theorem projectionUG138_41_41_17_13_5 : pluckerChunk 138 41 41 17 179 13 21 cML_projectionUG138_41_41_17_13 rIL_projectionUG138_41_41_17_13 450 26 64 2941945 126384499 = (2983326, 131122458) := by decide +kernel
private theorem projectionUG138_41_41_17_13_6 : pluckerChunk 138 41 41 17 179 13 21 cML_projectionUG138_41_41_17_13 rIL_projectionUG138_41_41_17_13 450 26 38 2983326 131122458 = (2983326, 131122458) := by decide +kernel
private theorem projectionUG138_41_41_17_13_7 : pluckerChunk 138 41 41 17 179 13 21 cML_projectionUG138_41_41_17_13 rIL_projectionUG138_41_41_17_13 450 26 12 2983326 131122458 = (2983326, 131122458) := by decide +kernel
private theorem projectionUG138_41_41_17_13_8 : pluckerChunk 138 41 41 17 179 13 21 cML_projectionUG138_41_41_17_13 rIL_projectionUG138_41_41_17_13 450 12 0 2983326 131122458 = (2983326, 131122458) := by decide +kernel
theorem projectionUG138_41_41_17_13 : pluckerUGFast 138 41 41 17 179 13 = (2983326, 131122458) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG138_41_41_17_13 root_projectionUG138_41_41_17_13 cm_projectionUG138_41_41_17_13 rl_projectionUG138_41_41_17_13
  rw [show 41 + 179 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_13_0]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_13_1]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_13_2]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_13_3]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_13_4]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_13_5]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_13_6]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_13_7]
  exact projectionUG138_41_41_17_13_8
private def cML_projectionUG138_41_41_17_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_projectionUG138_41_41_17_16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433]
private theorem cMF_projectionUG138_41_41_17_16 : cFastB 41 41 17 179 41 41 = 450 := by decide +kernel
private theorem root_projectionUG138_41_41_17_16 : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_projectionUG138_41_41_17_16 : buildCMid 41 41 17 179 (nmin (138 + 1) 41) 0 = cML_projectionUG138_41_41_17_16 := by decide +kernel
private theorem rl_projectionUG138_41_41_17_16 : buildRInf 16 450 200 1 = rIL_projectionUG138_41_41_17_16 := by decide +kernel
private theorem projectionUG138_41_41_17_16_0 : pluckerChunk 138 41 41 17 179 16 21 cML_projectionUG138_41_41_17_16 rIL_projectionUG138_41_41_17_16 450 26 194 0 0 = (191695, 3611355) := by decide +kernel
private theorem projectionUG138_41_41_17_16_1 : pluckerChunk 138 41 41 17 179 16 21 cML_projectionUG138_41_41_17_16 rIL_projectionUG138_41_41_17_16 450 26 168 191695 3611355 = (1117786, 25467903) := by decide +kernel
private theorem projectionUG138_41_41_17_16_2 : pluckerChunk 138 41 41 17 179 16 21 cML_projectionUG138_41_41_17_16 rIL_projectionUG138_41_41_17_16 450 26 142 1117786 25467903 = (1978334, 63737498) := by decide +kernel
private theorem projectionUG138_41_41_17_16_3 : pluckerChunk 138 41 41 17 179 16 21 cML_projectionUG138_41_41_17_16 rIL_projectionUG138_41_41_17_16 450 26 116 1978334 63737498 = (2534682, 102798689) := by decide +kernel
private theorem projectionUG138_41_41_17_16_4 : pluckerChunk 138 41 41 17 179 16 21 cML_projectionUG138_41_41_17_16 rIL_projectionUG138_41_41_17_16 450 26 90 2534682 102798689 = (2787086, 126858223) := by decide +kernel
private theorem projectionUG138_41_41_17_16_5 : pluckerChunk 138 41 41 17 179 16 21 cML_projectionUG138_41_41_17_16 rIL_projectionUG138_41_41_17_16 450 26 64 2787086 126858223 = (2811425, 129721111) := by decide +kernel
private theorem projectionUG138_41_41_17_16_6 : pluckerChunk 138 41 41 17 179 16 21 cML_projectionUG138_41_41_17_16 rIL_projectionUG138_41_41_17_16 450 26 38 2811425 129721111 = (2811425, 129721111) := by decide +kernel
private theorem projectionUG138_41_41_17_16_7 : pluckerChunk 138 41 41 17 179 16 21 cML_projectionUG138_41_41_17_16 rIL_projectionUG138_41_41_17_16 450 26 12 2811425 129721111 = (2811425, 129721111) := by decide +kernel
private theorem projectionUG138_41_41_17_16_8 : pluckerChunk 138 41 41 17 179 16 21 cML_projectionUG138_41_41_17_16 rIL_projectionUG138_41_41_17_16 450 12 0 2811425 129721111 = (2811425, 129721111) := by decide +kernel
theorem projectionUG138_41_41_17_16 : pluckerUGFast 138 41 41 17 179 16 = (2811425, 129721111) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG138_41_41_17_16 root_projectionUG138_41_41_17_16 cm_projectionUG138_41_41_17_16 rl_projectionUG138_41_41_17_16
  rw [show 41 + 179 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_16_0]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_16_1]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_16_2]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_16_3]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_16_4]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_16_5]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_16_6]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, projectionUG138_41_41_17_16_7]
  exact projectionUG138_41_41_17_16_8
theorem projectionStats141_42_42_19 : triStatsFast 141 42 42 19 = (58080, 4685000, 1571550) := by decide +kernel

private theorem projectionRank103_141_42_42_19_0 : triRankChunk 103 42 42 19 70 72 0 = 334285 := by decide +kernel
private theorem projectionRank103_141_42_42_19_1 : triRankChunk 103 42 42 19 70 2 334285 = 1749041 := by decide +kernel
private theorem projectionRank103_141_42_42_19_2 : triRankChunk 103 42 42 19 2 0 1749041 = 1749450 := by decide +kernel
theorem projectionRank103_141_42_42_19 : triRankFastB 103 141 42 42 19 = 1749450 := by
  apply triRankFastB_of_chunk
  rw [show 141 + 1 = 70 + 72 by decide, triRankChunk_add, Nat.zero_add, projectionRank103_141_42_42_19_0]
  rw [show 72 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, projectionRank103_141_42_42_19_1]
  exact projectionRank103_141_42_42_19_2
private def cML_projectionUG141_42_42_19_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 309, 327, 344, 360, 375, 389, 402, 414, 425, 435, 444, 452, 459, 465, 470, 474, 477, 479]
private def rIL_projectionUG141_42_42_19_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466]
private theorem cMF_projectionUG141_42_42_19_3 : cFastB 42 42 19 183 42 42 = 480 := by decide +kernel
private theorem root_projectionUG141_42_42_19_3 : Nat.sqrt 480 = 21 := by decide +kernel
private theorem cm_projectionUG141_42_42_19_3 : buildCMid 42 42 19 183 (nmin (141 + 1) 42) 0 = cML_projectionUG141_42_42_19_3 := by decide +kernel
private theorem rl_projectionUG141_42_42_19_3 : buildRInf 3 480 200 1 = rIL_projectionUG141_42_42_19_3 := by decide +kernel
private theorem projectionUG141_42_42_19_3_0 : pluckerChunk 141 42 42 19 183 3 21 cML_projectionUG141_42_42_19_3 rIL_projectionUG141_42_42_19_3 480 26 199 0 0 = (219359, 1280152) := by decide +kernel
private theorem projectionUG141_42_42_19_3_1 : pluckerChunk 141 42 42 19 183 3 21 cML_projectionUG141_42_42_19_3 rIL_projectionUG141_42_42_19_3 480 26 173 219359 1280152 = (1346974, 11765746) := by decide +kernel
private theorem projectionUG141_42_42_19_3_2 : pluckerChunk 141 42 42 19 183 3 21 cML_projectionUG141_42_42_19_3 rIL_projectionUG141_42_42_19_3 480 26 147 1346974 11765746 = (2544682, 41166070) := by decide +kernel
private theorem projectionUG141_42_42_19_3_3 : pluckerChunk 141 42 42 19 183 3 21 cML_projectionUG141_42_42_19_3 rIL_projectionUG141_42_42_19_3 480 26 121 2544682 41166070 = (3426576, 84784164) := by decide +kernel
private theorem projectionUG141_42_42_19_3_4 : pluckerChunk 141 42 42 19 183 3 21 cML_projectionUG141_42_42_19_3 rIL_projectionUG141_42_42_19_3 480 26 95 3426576 84784164 = (3983990, 126562186) := by decide +kernel
private theorem projectionUG141_42_42_19_3_5 : pluckerChunk 141 42 42 19 183 3 21 cML_projectionUG141_42_42_19_3 rIL_projectionUG141_42_42_19_3 480 26 69 3983990 126562186 = (4221665, 150163823) := by decide +kernel
private theorem projectionUG141_42_42_19_3_6 : pluckerChunk 141 42 42 19 183 3 21 cML_projectionUG141_42_42_19_3 rIL_projectionUG141_42_42_19_3 480 26 43 4221665 150163823 = (4246720, 153185984) := by decide +kernel
private theorem projectionUG141_42_42_19_3_7 : pluckerChunk 141 42 42 19 183 3 21 cML_projectionUG141_42_42_19_3 rIL_projectionUG141_42_42_19_3 480 26 17 4246720 153185984 = (4246720, 153185984) := by decide +kernel
private theorem projectionUG141_42_42_19_3_8 : pluckerChunk 141 42 42 19 183 3 21 cML_projectionUG141_42_42_19_3 rIL_projectionUG141_42_42_19_3 480 17 0 4246720 153185984 = (4246720, 153185984) := by decide +kernel
theorem projectionUG141_42_42_19_3 : pluckerUGFast 141 42 42 19 183 3 = (4246720, 153185984) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG141_42_42_19_3 root_projectionUG141_42_42_19_3 cm_projectionUG141_42_42_19_3 rl_projectionUG141_42_42_19_3
  rw [show 42 + 183 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_3_0]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_3_1]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_3_2]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_3_3]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_3_4]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_3_5]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_3_6]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_3_7]
  exact projectionUG141_42_42_19_3_8
private def cML_projectionUG141_42_42_19_34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 309, 327, 344, 360, 375, 389, 402, 414, 425, 435, 444, 452, 459, 465, 470, 474, 477, 479]
private def rIL_projectionUG141_42_42_19_34 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469]
private theorem cMF_projectionUG141_42_42_19_34 : cFastB 42 42 19 183 42 42 = 480 := by decide +kernel
private theorem root_projectionUG141_42_42_19_34 : Nat.sqrt 480 = 21 := by decide +kernel
private theorem cm_projectionUG141_42_42_19_34 : buildCMid 42 42 19 183 (nmin (141 + 1) 42) 0 = cML_projectionUG141_42_42_19_34 := by decide +kernel
private theorem rl_projectionUG141_42_42_19_34 : buildRInf 34 480 200 1 = rIL_projectionUG141_42_42_19_34 := by decide +kernel
private theorem projectionUG141_42_42_19_34_0 : pluckerChunk 141 42 42 19 183 34 21 cML_projectionUG141_42_42_19_34 rIL_projectionUG141_42_42_19_34 480 26 199 0 0 = (165760, 6107100) := by decide +kernel
private theorem projectionUG141_42_42_19_34_1 : pluckerChunk 141 42 42 19 183 34 21 cML_projectionUG141_42_42_19_34 rIL_projectionUG141_42_42_19_34 480 26 173 165760 6107100 = (975593, 39531658) := by decide +kernel
private theorem projectionUG141_42_42_19_34_2 : pluckerChunk 141 42 42 19 183 34 21 cML_projectionUG141_42_42_19_34 rIL_projectionUG141_42_42_19_34 480 26 147 975593 39531658 = (1710171, 84758164) := by decide +kernel
private theorem projectionUG141_42_42_19_34_3 : pluckerChunk 141 42 42 19 183 34 21 cML_projectionUG141_42_42_19_34 rIL_projectionUG141_42_42_19_34 480 26 121 1710171 84758164 = (2120269, 120484166) := by decide +kernel
private theorem projectionUG141_42_42_19_34_4 : pluckerChunk 141 42 42 19 183 34 21 cML_projectionUG141_42_42_19_34 rIL_projectionUG141_42_42_19_34 480 26 95 2120269 120484166 = (2223377, 131904156) := by decide +kernel
private theorem projectionUG141_42_42_19_34_5 : pluckerChunk 141 42 42 19 183 34 21 cML_projectionUG141_42_42_19_34 rIL_projectionUG141_42_42_19_34 480 26 69 2223377 131904156 = (2223447, 131913769) := by decide +kernel
private theorem projectionUG141_42_42_19_34_6 : pluckerChunk 141 42 42 19 183 34 21 cML_projectionUG141_42_42_19_34 rIL_projectionUG141_42_42_19_34 480 26 43 2223447 131913769 = (2223447, 131913769) := by decide +kernel
private theorem projectionUG141_42_42_19_34_7 : pluckerChunk 141 42 42 19 183 34 21 cML_projectionUG141_42_42_19_34 rIL_projectionUG141_42_42_19_34 480 26 17 2223447 131913769 = (2223447, 131913769) := by decide +kernel
private theorem projectionUG141_42_42_19_34_8 : pluckerChunk 141 42 42 19 183 34 21 cML_projectionUG141_42_42_19_34 rIL_projectionUG141_42_42_19_34 480 17 0 2223447 131913769 = (2223447, 131913769) := by decide +kernel
theorem projectionUG141_42_42_19_34 : pluckerUGFast 141 42 42 19 183 34 = (2223447, 131913769) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG141_42_42_19_34 root_projectionUG141_42_42_19_34 cm_projectionUG141_42_42_19_34 rl_projectionUG141_42_42_19_34
  rw [show 42 + 183 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_34_0]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_34_1]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_34_2]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_34_3]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_34_4]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_34_5]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_34_6]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_34_7]
  exact projectionUG141_42_42_19_34_8
private def cML_projectionUG141_42_42_19_36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 309, 327, 344, 360, 375, 389, 402, 414, 425, 435, 444, 452, 459, 465, 470, 474, 477, 479]
private def rIL_projectionUG141_42_42_19_36 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469]
private theorem cMF_projectionUG141_42_42_19_36 : cFastB 42 42 19 183 42 42 = 480 := by decide +kernel
private theorem root_projectionUG141_42_42_19_36 : Nat.sqrt 480 = 21 := by decide +kernel
private theorem cm_projectionUG141_42_42_19_36 : buildCMid 42 42 19 183 (nmin (141 + 1) 42) 0 = cML_projectionUG141_42_42_19_36 := by decide +kernel
private theorem rl_projectionUG141_42_42_19_36 : buildRInf 36 480 200 1 = rIL_projectionUG141_42_42_19_36 := by decide +kernel
private theorem projectionUG141_42_42_19_36_0 : pluckerChunk 141 42 42 19 183 36 21 cML_projectionUG141_42_42_19_36 rIL_projectionUG141_42_42_19_36 480 26 199 0 0 = (162302, 6304402) := by decide +kernel
private theorem projectionUG141_42_42_19_36_1 : pluckerChunk 141 42 42 19 183 36 21 cML_projectionUG141_42_42_19_36 rIL_projectionUG141_42_42_19_36 480 26 173 162302 6304402 = (952293, 40490210) := by decide +kernel
private theorem projectionUG141_42_42_19_36_2 : pluckerChunk 141 42 42 19 183 36 21 cML_projectionUG141_42_42_19_36 rIL_projectionUG141_42_42_19_36 480 26 147 952293 40490210 = (1661911, 85584948) := by decide +kernel
private theorem projectionUG141_42_42_19_36_3 : pluckerChunk 141 42 42 19 183 36 21 cML_projectionUG141_42_42_19_36 rIL_projectionUG141_42_42_19_36 480 26 121 1661911 85584948 = (2047049, 119881256) := by decide +kernel
private theorem projectionUG141_42_42_19_36_4 : pluckerChunk 141 42 42 19 183 36 21 cML_projectionUG141_42_42_19_36 rIL_projectionUG141_42_42_19_36 480 26 95 2047049 119881256 = (2132121, 129440063) := by decide +kernel
private theorem projectionUG141_42_42_19_36_5 : pluckerChunk 141 42 42 19 183 36 21 cML_projectionUG141_42_42_19_36 rIL_projectionUG141_42_42_19_36 480 26 69 2132121 129440063 = (2132121, 129440063) := by decide +kernel
private theorem projectionUG141_42_42_19_36_6 : pluckerChunk 141 42 42 19 183 36 21 cML_projectionUG141_42_42_19_36 rIL_projectionUG141_42_42_19_36 480 26 43 2132121 129440063 = (2132121, 129440063) := by decide +kernel
private theorem projectionUG141_42_42_19_36_7 : pluckerChunk 141 42 42 19 183 36 21 cML_projectionUG141_42_42_19_36 rIL_projectionUG141_42_42_19_36 480 26 17 2132121 129440063 = (2132121, 129440063) := by decide +kernel
private theorem projectionUG141_42_42_19_36_8 : pluckerChunk 141 42 42 19 183 36 21 cML_projectionUG141_42_42_19_36 rIL_projectionUG141_42_42_19_36 480 17 0 2132121 129440063 = (2132121, 129440063) := by decide +kernel
theorem projectionUG141_42_42_19_36 : pluckerUGFast 141 42 42 19 183 36 = (2132121, 129440063) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG141_42_42_19_36 root_projectionUG141_42_42_19_36 cm_projectionUG141_42_42_19_36 rl_projectionUG141_42_42_19_36
  rw [show 42 + 183 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_36_0]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_36_1]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_36_2]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_36_3]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_36_4]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_36_5]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_36_6]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_36_7]
  exact projectionUG141_42_42_19_36_8
private def cML_projectionUG141_42_42_19_42 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 309, 327, 344, 360, 375, 389, 402, 414, 425, 435, 444, 452, 459, 465, 470, 474, 477, 479]
private def rIL_projectionUG141_42_42_19_42 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469]
private theorem cMF_projectionUG141_42_42_19_42 : cFastB 42 42 19 183 42 42 = 480 := by decide +kernel
private theorem root_projectionUG141_42_42_19_42 : Nat.sqrt 480 = 21 := by decide +kernel
private theorem cm_projectionUG141_42_42_19_42 : buildCMid 42 42 19 183 (nmin (141 + 1) 42) 0 = cML_projectionUG141_42_42_19_42 := by decide +kernel
private theorem rl_projectionUG141_42_42_19_42 : buildRInf 42 480 200 1 = rIL_projectionUG141_42_42_19_42 := by decide +kernel
private theorem projectionUG141_42_42_19_42_0 : pluckerChunk 141 42 42 19 183 42 21 cML_projectionUG141_42_42_19_42 rIL_projectionUG141_42_42_19_42 480 26 199 0 0 = (151928, 6813316) := by decide +kernel
private theorem projectionUG141_42_42_19_42_1 : pluckerChunk 141 42 42 19 183 42 21 cML_projectionUG141_42_42_19_42 rIL_projectionUG141_42_42_19_42 480 26 173 151928 6813316 = (882393, 42806666) := by decide +kernel
private theorem projectionUG141_42_42_19_42_2 : pluckerChunk 141 42 42 19 183 42 21 cML_projectionUG141_42_42_19_42 rIL_projectionUG141_42_42_19_42 480 26 147 882393 42806666 = (1517131, 86907060) := by decide +kernel
private theorem projectionUG141_42_42_19_42_3 : pluckerChunk 141 42 42 19 183 42 21 cML_projectionUG141_42_42_19_42 rIL_projectionUG141_42_42_19_42 480 26 121 1517131 86907060 = (1827428, 116318729) := by decide +kernel
private theorem projectionUG141_42_42_19_42_4 : pluckerChunk 141 42 42 19 183 42 21 cML_projectionUG141_42_42_19_42 rIL_projectionUG141_42_42_19_42 480 26 95 1827428 116318729 = (1869663, 121274801) := by decide +kernel
private theorem projectionUG141_42_42_19_42_5 : pluckerChunk 141 42 42 19 183 42 21 cML_projectionUG141_42_42_19_42 rIL_projectionUG141_42_42_19_42 480 26 69 1869663 121274801 = (1869663, 121274801) := by decide +kernel
private theorem projectionUG141_42_42_19_42_6 : pluckerChunk 141 42 42 19 183 42 21 cML_projectionUG141_42_42_19_42 rIL_projectionUG141_42_42_19_42 480 26 43 1869663 121274801 = (1869663, 121274801) := by decide +kernel
private theorem projectionUG141_42_42_19_42_7 : pluckerChunk 141 42 42 19 183 42 21 cML_projectionUG141_42_42_19_42 rIL_projectionUG141_42_42_19_42 480 26 17 1869663 121274801 = (1869663, 121274801) := by decide +kernel
private theorem projectionUG141_42_42_19_42_8 : pluckerChunk 141 42 42 19 183 42 21 cML_projectionUG141_42_42_19_42 rIL_projectionUG141_42_42_19_42 480 17 0 1869663 121274801 = (1869663, 121274801) := by decide +kernel
theorem projectionUG141_42_42_19_42 : pluckerUGFast 141 42 42 19 183 42 = (1869663, 121274801) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG141_42_42_19_42 root_projectionUG141_42_42_19_42 cm_projectionUG141_42_42_19_42 rl_projectionUG141_42_42_19_42
  rw [show 42 + 183 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_42_0]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_42_1]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_42_2]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_42_3]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_42_4]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_42_5]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_42_6]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG141_42_42_19_42_7]
  exact projectionUG141_42_42_19_42_8
theorem projectionStats149_45_45_17 : triStatsFast 149 45 45 17 = (66555, 5681796, 1889067) := by decide +kernel

private theorem projectionRank109_149_45_45_17_0 : triRankChunk 109 45 45 17 70 80 0 = 346335 := by decide +kernel
private theorem projectionRank109_149_45_45_17_1 : triRankChunk 109 45 45 17 70 10 346335 = 2098784 := by decide +kernel
private theorem projectionRank109_149_45_45_17_2 : triRankChunk 109 45 45 17 10 0 2098784 = 2121279 := by decide +kernel
theorem projectionRank109_149_45_45_17 : triRankFastB 109 149 45 45 17 = 2121279 := by
  apply triRankFastB_of_chunk
  rw [show 149 + 1 = 70 + 80 by decide, triRankChunk_add, Nat.zero_add, projectionRank109_149_45_45_17_0]
  rw [show 80 = 70 + 10 by decide, triRankChunk_add, Nat.zero_add, projectionRank109_149_45_45_17_1]
  exact projectionRank109_149_45_45_17_2
private def cML_projectionUG149_45_45_17_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 386, 402, 417, 431, 444, 456, 467, 477, 486, 494, 501, 507, 512, 516, 519, 521]
private def rIL_projectionUG149_45_45_17_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504]
private theorem cMF_projectionUG149_45_45_17_11 : cFastB 45 45 17 194 45 45 = 522 := by decide +kernel
private theorem root_projectionUG149_45_45_17_11 : Nat.sqrt 522 = 22 := by decide +kernel
private theorem cm_projectionUG149_45_45_17_11 : buildCMid 45 45 17 194 (nmin (149 + 1) 45) 0 = cML_projectionUG149_45_45_17_11 := by decide +kernel
private theorem rl_projectionUG149_45_45_17_11 : buildRInf 11 522 200 1 = rIL_projectionUG149_45_45_17_11 := by decide +kernel
private theorem projectionUG149_45_45_17_11_0 : pluckerChunk 149 45 45 17 194 11 22 cML_projectionUG149_45_45_17_11 rIL_projectionUG149_45_45_17_11 522 26 213 0 0 = (219359, 3035024) := by decide +kernel
private theorem projectionUG149_45_45_17_11_1 : pluckerChunk 149 45 45 17 194 11 22 cML_projectionUG149_45_45_17_11 rIL_projectionUG149_45_45_17_11 522 26 187 219359 3035024 = (1371003, 23111453) := by decide +kernel
private theorem projectionUG149_45_45_17_11_2 : pluckerChunk 149 45 45 17 194 11 22 cML_projectionUG149_45_45_17_11 rIL_projectionUG149_45_45_17_11 522 26 161 1371003 23111453 = (2620044, 66947391) := by decide +kernel
private theorem projectionUG149_45_45_17_11_3 : pluckerChunk 149 45 45 17 194 11 22 cML_projectionUG149_45_45_17_11 rIL_projectionUG149_45_45_17_11 522 26 135 2620044 66947391 = (3517044, 121539552) := by decide +kernel
private theorem projectionUG149_45_45_17_11_4 : pluckerChunk 149 45 45 17 194 11 22 cML_projectionUG149_45_45_17_11 rIL_projectionUG149_45_45_17_11 522 26 109 3517044 121539552 = (4061172, 168609861) := by decide +kernel
private theorem projectionUG149_45_45_17_11_5 : pluckerChunk 149 45 45 17 194 11 22 cML_projectionUG149_45_45_17_11 rIL_projectionUG149_45_45_17_11 522 26 83 4061172 168609861 = (4258919, 190580800) := by decide +kernel
private theorem projectionUG149_45_45_17_11_6 : pluckerChunk 149 45 45 17 194 11 22 cML_projectionUG149_45_45_17_11 rIL_projectionUG149_45_45_17_11 522 26 57 4258919 190580800 = (4267464, 191723314) := by decide +kernel
private theorem projectionUG149_45_45_17_11_7 : pluckerChunk 149 45 45 17 194 11 22 cML_projectionUG149_45_45_17_11 rIL_projectionUG149_45_45_17_11 522 26 31 4267464 191723314 = (4267464, 191723314) := by decide +kernel
private theorem projectionUG149_45_45_17_11_8 : pluckerChunk 149 45 45 17 194 11 22 cML_projectionUG149_45_45_17_11 rIL_projectionUG149_45_45_17_11 522 26 5 4267464 191723314 = (4267464, 191723314) := by decide +kernel
private theorem projectionUG149_45_45_17_11_9 : pluckerChunk 149 45 45 17 194 11 22 cML_projectionUG149_45_45_17_11 rIL_projectionUG149_45_45_17_11 522 5 0 4267464 191723314 = (4267464, 191723314) := by decide +kernel
theorem projectionUG149_45_45_17_11 : pluckerUGFast 149 45 45 17 194 11 = (4267464, 191723314) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG149_45_45_17_11 root_projectionUG149_45_45_17_11 cm_projectionUG149_45_45_17_11 rl_projectionUG149_45_45_17_11
  rw [show 45 + 194 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_11_0]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_11_1]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_11_2]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_11_3]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_11_4]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_11_5]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_11_6]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_11_7]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_11_8]
  exact projectionUG149_45_45_17_11_9
private def cML_projectionUG149_45_45_17_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 386, 402, 417, 431, 444, 456, 467, 477, 486, 494, 501, 507, 512, 516, 519, 521]
private def rIL_projectionUG149_45_45_17_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495]
private theorem cMF_projectionUG149_45_45_17_12 : cFastB 45 45 17 194 45 45 = 522 := by decide +kernel
private theorem root_projectionUG149_45_45_17_12 : Nat.sqrt 522 = 22 := by decide +kernel
private theorem cm_projectionUG149_45_45_17_12 : buildCMid 45 45 17 194 (nmin (149 + 1) 45) 0 = cML_projectionUG149_45_45_17_12 := by decide +kernel
private theorem rl_projectionUG149_45_45_17_12 : buildRInf 12 522 200 1 = rIL_projectionUG149_45_45_17_12 := by decide +kernel
private theorem projectionUG149_45_45_17_12_0 : pluckerChunk 149 45 45 17 194 12 22 cML_projectionUG149_45_45_17_12 rIL_projectionUG149_45_45_17_12 522 26 213 0 0 = (217630, 3228770) := by decide +kernel
private theorem projectionUG149_45_45_17_12_1 : pluckerChunk 149 45 45 17 194 12 22 cML_projectionUG149_45_45_17_12 rIL_projectionUG149_45_45_17_12 522 26 187 217630 3228770 = (1358772, 24295711) := by decide +kernel
private theorem projectionUG149_45_45_17_12_2 : pluckerChunk 149 45 45 17 194 12 22 cML_projectionUG149_45_45_17_12 rIL_projectionUG149_45_45_17_12 522 26 161 1358772 24295711 = (2590166, 69119772) := by decide +kernel
private theorem projectionUG149_45_45_17_12_3 : pluckerChunk 149 45 45 17 194 12 22 cML_projectionUG149_45_45_17_12 rIL_projectionUG149_45_45_17_12 522 26 135 2590166 69119772 = (3469148, 123795783) := by decide +kernel
private theorem projectionUG149_45_45_17_12_4 : pluckerChunk 149 45 45 17 194 12 22 cML_projectionUG149_45_45_17_12 rIL_projectionUG149_45_45_17_12 522 26 109 3469148 123795783 = (3995258, 170013006) := by decide +kernel
private theorem projectionUG149_45_45_17_12_5 : pluckerChunk 149 45 45 17 194 12 22 cML_projectionUG149_45_45_17_12 rIL_projectionUG149_45_45_17_12 522 26 83 3995258 170013006 = (4176571, 190388408) := by decide +kernel
private theorem projectionUG149_45_45_17_12_6 : pluckerChunk 149 45 45 17 194 12 22 cML_projectionUG149_45_45_17_12 rIL_projectionUG149_45_45_17_12 522 26 57 4176571 190388408 = (4182311, 191164822) := by decide +kernel
private theorem projectionUG149_45_45_17_12_7 : pluckerChunk 149 45 45 17 194 12 22 cML_projectionUG149_45_45_17_12 rIL_projectionUG149_45_45_17_12 522 26 31 4182311 191164822 = (4182311, 191164822) := by decide +kernel
private theorem projectionUG149_45_45_17_12_8 : pluckerChunk 149 45 45 17 194 12 22 cML_projectionUG149_45_45_17_12 rIL_projectionUG149_45_45_17_12 522 26 5 4182311 191164822 = (4182311, 191164822) := by decide +kernel
private theorem projectionUG149_45_45_17_12_9 : pluckerChunk 149 45 45 17 194 12 22 cML_projectionUG149_45_45_17_12 rIL_projectionUG149_45_45_17_12 522 5 0 4182311 191164822 = (4182311, 191164822) := by decide +kernel
theorem projectionUG149_45_45_17_12 : pluckerUGFast 149 45 45 17 194 12 = (4182311, 191164822) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG149_45_45_17_12 root_projectionUG149_45_45_17_12 cm_projectionUG149_45_45_17_12 rl_projectionUG149_45_45_17_12
  rw [show 45 + 194 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_12_0]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_12_1]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_12_2]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_12_3]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_12_4]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_12_5]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_12_6]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_12_7]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_12_8]
  exact projectionUG149_45_45_17_12_9
private def cML_projectionUG149_45_45_17_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 386, 402, 417, 431, 444, 456, 467, 477, 486, 494, 501, 507, 512, 516, 519, 521]
private def rIL_projectionUG149_45_45_17_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497]
private theorem cMF_projectionUG149_45_45_17_14 : cFastB 45 45 17 194 45 45 = 522 := by decide +kernel
private theorem root_projectionUG149_45_45_17_14 : Nat.sqrt 522 = 22 := by decide +kernel
private theorem cm_projectionUG149_45_45_17_14 : buildCMid 45 45 17 194 (nmin (149 + 1) 45) 0 = cML_projectionUG149_45_45_17_14 := by decide +kernel
private theorem rl_projectionUG149_45_45_17_14 : buildRInf 14 522 200 1 = rIL_projectionUG149_45_45_17_14 := by decide +kernel
private theorem projectionUG149_45_45_17_14_0 : pluckerChunk 149 45 45 17 194 14 22 cML_projectionUG149_45_45_17_14 rIL_projectionUG149_45_45_17_14 522 26 213 0 0 = (214172, 3605888) := by decide +kernel
private theorem projectionUG149_45_45_17_14_1 : pluckerChunk 149 45 45 17 194 14 22 cML_projectionUG149_45_45_17_14 rIL_projectionUG149_45_45_17_14 522 26 187 214172 3605888 = (1334381, 26583451) := by decide +kernel
private theorem projectionUG149_45_45_17_14_2 : pluckerChunk 149 45 45 17 194 14 22 cML_projectionUG149_45_45_17_14 rIL_projectionUG149_45_45_17_14 522 26 161 1334381 26583451 = (2532417, 73151926) := by decide +kernel
private theorem projectionUG149_45_45_17_14_3 : pluckerChunk 149 45 45 17 194 14 22 cML_projectionUG149_45_45_17_14 rIL_projectionUG149_45_45_17_14 522 26 135 2532417 73151926 = (3377703, 127848893) := by decide +kernel
private theorem projectionUG149_45_45_17_14_4 : pluckerChunk 149 45 45 17 194 14 22 cML_projectionUG149_45_45_17_14 rIL_projectionUG149_45_45_17_14 522 26 109 3377703 127848893 = (3870117, 172334880) := by decide +kernel
private theorem projectionUG149_45_45_17_14_5 : pluckerChunk 149 45 45 17 194 14 22 cML_projectionUG149_45_45_17_14 rIL_projectionUG149_45_45_17_14 522 26 83 3870117 172334880 = (4021744, 189726002) := by decide +kernel
private theorem projectionUG149_45_45_17_14_6 : pluckerChunk 149 45 45 17 194 14 22 cML_projectionUG149_45_45_17_14 rIL_projectionUG149_45_45_17_14 522 26 57 4021744 189726002 = (4023988, 190036559) := by decide +kernel
private theorem projectionUG149_45_45_17_14_7 : pluckerChunk 149 45 45 17 194 14 22 cML_projectionUG149_45_45_17_14 rIL_projectionUG149_45_45_17_14 522 26 31 4023988 190036559 = (4023988, 190036559) := by decide +kernel
private theorem projectionUG149_45_45_17_14_8 : pluckerChunk 149 45 45 17 194 14 22 cML_projectionUG149_45_45_17_14 rIL_projectionUG149_45_45_17_14 522 26 5 4023988 190036559 = (4023988, 190036559) := by decide +kernel
private theorem projectionUG149_45_45_17_14_9 : pluckerChunk 149 45 45 17 194 14 22 cML_projectionUG149_45_45_17_14 rIL_projectionUG149_45_45_17_14 522 5 0 4023988 190036559 = (4023988, 190036559) := by decide +kernel
theorem projectionUG149_45_45_17_14 : pluckerUGFast 149 45 45 17 194 14 = (4023988, 190036559) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG149_45_45_17_14 root_projectionUG149_45_45_17_14 cm_projectionUG149_45_45_17_14 rl_projectionUG149_45_45_17_14
  rw [show 45 + 194 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_14_0]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_14_1]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_14_2]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_14_3]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_14_4]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_14_5]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_14_6]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_14_7]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_14_8]
  exact projectionUG149_45_45_17_14_9
private def cML_projectionUG149_45_45_17_17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 386, 402, 417, 431, 444, 456, 467, 477, 486, 494, 501, 507, 512, 516, 519, 521]
private def rIL_projectionUG149_45_45_17_17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502]
private theorem cMF_projectionUG149_45_45_17_17 : cFastB 45 45 17 194 45 45 = 522 := by decide +kernel
private theorem root_projectionUG149_45_45_17_17 : Nat.sqrt 522 = 22 := by decide +kernel
private theorem cm_projectionUG149_45_45_17_17 : buildCMid 45 45 17 194 (nmin (149 + 1) 45) 0 = cML_projectionUG149_45_45_17_17 := by decide +kernel
private theorem rl_projectionUG149_45_45_17_17 : buildRInf 17 522 200 1 = rIL_projectionUG149_45_45_17_17 := by decide +kernel
private theorem projectionUG149_45_45_17_17_0 : pluckerChunk 149 45 45 17 194 17 22 cML_projectionUG149_45_45_17_17 rIL_projectionUG149_45_45_17_17 522 26 213 0 0 = (208985, 4145630) := by decide +kernel
private theorem projectionUG149_45_45_17_17_1 : pluckerChunk 149 45 45 17 194 17 22 cML_projectionUG149_45_45_17_17 rIL_projectionUG149_45_45_17_17 522 26 187 208985 4145630 = (1297995, 29812922) := by decide +kernel
private theorem projectionUG149_45_45_17_17_2 : pluckerChunk 149 45 45 17 194 17 22 cML_projectionUG149_45_45_17_17 rIL_projectionUG149_45_45_17_17 522 26 161 1297995 29812922 = (2449608, 78531462) := by decide +kernel
private theorem projectionUG149_45_45_17_17_3 : pluckerChunk 149 45 45 17 194 17 22 cML_projectionUG149_45_45_17_17 rIL_projectionUG149_45_45_17_17 522 26 135 2449608 78531462 = (3248354, 132967909) := by decide +kernel
private theorem projectionUG149_45_45_17_17_4 : pluckerChunk 149 45 45 17 194 17 22 cML_projectionUG149_45_45_17_17 rIL_projectionUG149_45_45_17_17 522 26 109 3248354 132967909 = (3694228, 174773290) := by decide +kernel
private theorem projectionUG149_45_45_17_17_5 : pluckerChunk 149 45 45 17 194 17 22 cML_projectionUG149_45_45_17_17 rIL_projectionUG149_45_45_17_17 522 26 83 3694228 174773290 = (3807896, 188157794) := by decide +kernel
private theorem projectionUG149_45_45_17_17_6 : pluckerChunk 149 45 45 17 194 17 22 cML_projectionUG149_45_45_17_17 rIL_projectionUG149_45_45_17_17 522 26 57 3807896 188157794 = (3808139, 188192659) := by decide +kernel
private theorem projectionUG149_45_45_17_17_7 : pluckerChunk 149 45 45 17 194 17 22 cML_projectionUG149_45_45_17_17 rIL_projectionUG149_45_45_17_17 522 26 31 3808139 188192659 = (3808139, 188192659) := by decide +kernel
private theorem projectionUG149_45_45_17_17_8 : pluckerChunk 149 45 45 17 194 17 22 cML_projectionUG149_45_45_17_17 rIL_projectionUG149_45_45_17_17 522 26 5 3808139 188192659 = (3808139, 188192659) := by decide +kernel
private theorem projectionUG149_45_45_17_17_9 : pluckerChunk 149 45 45 17 194 17 22 cML_projectionUG149_45_45_17_17 rIL_projectionUG149_45_45_17_17 522 5 0 3808139 188192659 = (3808139, 188192659) := by decide +kernel
theorem projectionUG149_45_45_17_17 : pluckerUGFast 149 45 45 17 194 17 = (3808139, 188192659) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG149_45_45_17_17 root_projectionUG149_45_45_17_17 cm_projectionUG149_45_45_17_17 rl_projectionUG149_45_45_17_17
  rw [show 45 + 194 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_17_0]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_17_1]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_17_2]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_17_3]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_17_4]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_17_5]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_17_6]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_17_7]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, projectionUG149_45_45_17_17_8]
  exact projectionUG149_45_45_17_17_9

end Koala7000.MiddleBanks
