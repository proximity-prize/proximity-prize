import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part4
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats58_16_16_6 : triStatsFast 58 16 16 6 = (3927, 129052, 39263) := by decide +kernel

private theorem projectionRank42_58_16_16_6_0 : triRankChunk 42 16 16 6 59 0 0 = 48930 := by decide +kernel
theorem projectionRank42_58_16_16_6 : triRankFastB 42 58 16 16 6 = 48930 := by
  apply triRankFastB_of_chunk
  exact projectionRank42_58_16_16_6_0
private def cML_projectionUG58_16_16_6_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_projectionUG58_16_16_6_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_projectionUG58_16_16_6_0 : cFastB 16 16 6 74 16 16 = 77 := by decide +kernel
private theorem root_projectionUG58_16_16_6_0 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_projectionUG58_16_16_6_0 : buildCMid 16 16 6 74 (nmin (58 + 1) 16) 0 = cML_projectionUG58_16_16_6_0 := by decide +kernel
private theorem rl_projectionUG58_16_16_6_0 : buildRInf 0 77 200 1 = rIL_projectionUG58_16_16_6_0 := by decide +kernel
private theorem projectionUG58_16_16_6_0_0 : pluckerChunk 58 16 16 6 74 0 8 cML_projectionUG58_16_16_6_0 rIL_projectionUG58_16_16_6_0 77 26 64 0 0 = (57995, 226687) := by decide +kernel
private theorem projectionUG58_16_16_6_0_1 : pluckerChunk 58 16 16 6 74 0 8 cML_projectionUG58_16_16_6_0 rIL_projectionUG58_16_16_6_0 77 26 38 57995 226687 = (117476, 1378377) := by decide +kernel
private theorem projectionUG58_16_16_6_0_2 : pluckerChunk 58 16 16 6 74 0 8 cML_projectionUG58_16_16_6_0 rIL_projectionUG58_16_16_6_0 77 26 12 117476 1378377 = (128905, 1838945) := by decide +kernel
private theorem projectionUG58_16_16_6_0_3 : pluckerChunk 58 16 16 6 74 0 8 cML_projectionUG58_16_16_6_0 rIL_projectionUG58_16_16_6_0 77 12 0 128905 1838945 = (128905, 1838945) := by decide +kernel
theorem projectionUG58_16_16_6_0 : pluckerUGFast 58 16 16 6 74 0 = (128905, 1838945) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG58_16_16_6_0 root_projectionUG58_16_16_6_0 cm_projectionUG58_16_16_6_0 rl_projectionUG58_16_16_6_0
  rw [show 16 + 74 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, projectionUG58_16_16_6_0_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, projectionUG58_16_16_6_0_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, projectionUG58_16_16_6_0_2]
  exact projectionUG58_16_16_6_0_3
private def cML_projectionUG58_16_16_6_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_projectionUG58_16_16_6_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_projectionUG58_16_16_6_1 : cFastB 16 16 6 74 16 16 = 77 := by decide +kernel
private theorem root_projectionUG58_16_16_6_1 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_projectionUG58_16_16_6_1 : buildCMid 16 16 6 74 (nmin (58 + 1) 16) 0 = cML_projectionUG58_16_16_6_1 := by decide +kernel
private theorem rl_projectionUG58_16_16_6_1 : buildRInf 1 77 200 1 = rIL_projectionUG58_16_16_6_1 := by decide +kernel
private theorem projectionUG58_16_16_6_1_0 : pluckerChunk 58 16 16 6 74 1 8 cML_projectionUG58_16_16_6_1 rIL_projectionUG58_16_16_6_1 77 26 64 0 0 = (56328, 294936) := by decide +kernel
private theorem projectionUG58_16_16_6_1_1 : pluckerChunk 58 16 16 6 74 1 8 cML_projectionUG58_16_16_6_1 rIL_projectionUG58_16_16_6_1 77 26 38 56328 294936 = (111014, 1476824) := by decide +kernel
private theorem projectionUG58_16_16_6_1_2 : pluckerChunk 58 16 16 6 74 1 8 cML_projectionUG58_16_16_6_1 rIL_projectionUG58_16_16_6_1 77 26 12 111014 1476824 = (119463, 1832009) := by decide +kernel
private theorem projectionUG58_16_16_6_1_3 : pluckerChunk 58 16 16 6 74 1 8 cML_projectionUG58_16_16_6_1 rIL_projectionUG58_16_16_6_1 77 12 0 119463 1832009 = (119463, 1832009) := by decide +kernel
theorem projectionUG58_16_16_6_1 : pluckerUGFast 58 16 16 6 74 1 = (119463, 1832009) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG58_16_16_6_1 root_projectionUG58_16_16_6_1 cm_projectionUG58_16_16_6_1 rl_projectionUG58_16_16_6_1
  rw [show 16 + 74 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, projectionUG58_16_16_6_1_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, projectionUG58_16_16_6_1_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, projectionUG58_16_16_6_1_2]
  exact projectionUG58_16_16_6_1_3
private def cML_projectionUG58_16_16_6_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_projectionUG58_16_16_6_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72]
private theorem cMF_projectionUG58_16_16_6_2 : cFastB 16 16 6 74 16 16 = 77 := by decide +kernel
private theorem root_projectionUG58_16_16_6_2 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_projectionUG58_16_16_6_2 : buildCMid 16 16 6 74 (nmin (58 + 1) 16) 0 = cML_projectionUG58_16_16_6_2 := by decide +kernel
private theorem rl_projectionUG58_16_16_6_2 : buildRInf 2 77 200 1 = rIL_projectionUG58_16_16_6_2 := by decide +kernel
private theorem projectionUG58_16_16_6_2_0 : pluckerChunk 58 16 16 6 74 2 8 cML_projectionUG58_16_16_6_2 rIL_projectionUG58_16_16_6_2 77 26 64 0 0 = (54750, 355700) := by decide +kernel
private theorem projectionUG58_16_16_6_2_1 : pluckerChunk 58 16 16 6 74 2 8 cML_projectionUG58_16_16_6_2 rIL_projectionUG58_16_16_6_2 77 26 38 54750 355700 = (105515, 1546526) := by decide +kernel
private theorem projectionUG58_16_16_6_2_2 : pluckerChunk 58 16 16 6 74 2 8 cML_projectionUG58_16_16_6_2 rIL_projectionUG58_16_16_6_2 77 26 12 105515 1546526 = (111854, 1822225) := by decide +kernel
private theorem projectionUG58_16_16_6_2_3 : pluckerChunk 58 16 16 6 74 2 8 cML_projectionUG58_16_16_6_2 rIL_projectionUG58_16_16_6_2 77 12 0 111854 1822225 = (111854, 1822225) := by decide +kernel
theorem projectionUG58_16_16_6_2 : pluckerUGFast 58 16 16 6 74 2 = (111854, 1822225) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG58_16_16_6_2 root_projectionUG58_16_16_6_2 cm_projectionUG58_16_16_6_2 rl_projectionUG58_16_16_6_2
  rw [show 16 + 74 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, projectionUG58_16_16_6_2_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, projectionUG58_16_16_6_2_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, projectionUG58_16_16_6_2_2]
  exact projectionUG58_16_16_6_2_3
private def cML_projectionUG58_16_16_6_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_projectionUG58_16_16_6_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70]
private theorem cMF_projectionUG58_16_16_6_4 : cFastB 16 16 6 74 16 16 = 77 := by decide +kernel
private theorem root_projectionUG58_16_16_6_4 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_projectionUG58_16_16_6_4 : buildCMid 16 16 6 74 (nmin (58 + 1) 16) 0 = cML_projectionUG58_16_16_6_4 := by decide +kernel
private theorem rl_projectionUG58_16_16_6_4 : buildRInf 4 77 200 1 = rIL_projectionUG58_16_16_6_4 := by decide +kernel
private theorem projectionUG58_16_16_6_4_0 : pluckerChunk 58 16 16 6 74 4 8 cML_projectionUG58_16_16_6_4 rIL_projectionUG58_16_16_6_4 77 26 64 0 0 = (51834, 458280) := by decide +kernel
private theorem projectionUG58_16_16_6_4_1 : pluckerChunk 58 16 16 6 74 4 8 cML_projectionUG58_16_16_6_4 rIL_projectionUG58_16_16_6_4 77 26 38 51834 458280 = (96437, 1632180) := by decide +kernel
private theorem projectionUG58_16_16_6_4_2 : pluckerChunk 58 16 16 6 74 4 8 cML_projectionUG58_16_16_6_4 rIL_projectionUG58_16_16_6_4 77 26 12 96437 1632180 = (100064, 1798551) := by decide +kernel
private theorem projectionUG58_16_16_6_4_3 : pluckerChunk 58 16 16 6 74 4 8 cML_projectionUG58_16_16_6_4 rIL_projectionUG58_16_16_6_4 77 12 0 100064 1798551 = (100064, 1798551) := by decide +kernel
theorem projectionUG58_16_16_6_4 : pluckerUGFast 58 16 16 6 74 4 = (100064, 1798551) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG58_16_16_6_4 root_projectionUG58_16_16_6_4 cm_projectionUG58_16_16_6_4 rl_projectionUG58_16_16_6_4
  rw [show 16 + 74 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, projectionUG58_16_16_6_4_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, projectionUG58_16_16_6_4_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, projectionUG58_16_16_6_4_2]
  exact projectionUG58_16_16_6_4_3
theorem projectionStats59_16_16_5 : triStatsFast 59 16 16 5 = (3744, 124890, 36424) := by decide +kernel

private theorem projectionRank43_59_16_16_5_0 : triRankChunk 43 16 16 5 60 0 0 = 48345 := by decide +kernel
theorem projectionRank43_59_16_16_5 : triRankFastB 43 59 16 16 5 = 48345 := by
  apply triRankFastB_of_chunk
  exact projectionRank43_59_16_16_5_0
private def cML_projectionUG59_16_16_5_0 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 62, 66, 69, 71]
private def rIL_projectionUG59_16_16_5_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_projectionUG59_16_16_5_0 : cFastB 16 16 5 75 16 16 = 72 := by decide +kernel
private theorem root_projectionUG59_16_16_5_0 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem cm_projectionUG59_16_16_5_0 : buildCMid 16 16 5 75 (nmin (59 + 1) 16) 0 = cML_projectionUG59_16_16_5_0 := by decide +kernel
private theorem rl_projectionUG59_16_16_5_0 : buildRInf 0 72 200 1 = rIL_projectionUG59_16_16_5_0 := by decide +kernel
private theorem projectionUG59_16_16_5_0_0 : pluckerChunk 59 16 16 5 75 0 8 cML_projectionUG59_16_16_5_0 rIL_projectionUG59_16_16_5_0 72 26 65 0 0 = (56133, 228192) := by decide +kernel
private theorem projectionUG59_16_16_5_0_1 : pluckerChunk 59 16 16 5 75 0 8 cML_projectionUG59_16_16_5_0 rIL_projectionUG59_16_16_5_0 72 26 39 56133 228192 = (112886, 1353289) := by decide +kernel
private theorem projectionUG59_16_16_5_0_2 : pluckerChunk 59 16 16 5 75 0 8 cML_projectionUG59_16_16_5_0 rIL_projectionUG59_16_16_5_0 72 26 13 112886 1353289 = (124262, 1819264) := by decide +kernel
private theorem projectionUG59_16_16_5_0_3 : pluckerChunk 59 16 16 5 75 0 8 cML_projectionUG59_16_16_5_0 rIL_projectionUG59_16_16_5_0 72 13 0 124262 1819264 = (124262, 1819264) := by decide +kernel
theorem projectionUG59_16_16_5_0 : pluckerUGFast 59 16 16 5 75 0 = (124262, 1819264) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG59_16_16_5_0 root_projectionUG59_16_16_5_0 cm_projectionUG59_16_16_5_0 rl_projectionUG59_16_16_5_0
  rw [show 16 + 75 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_5_0_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_5_0_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_5_0_2]
  exact projectionUG59_16_16_5_0_3
private def cML_projectionUG59_16_16_5_1 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 62, 66, 69, 71]
private def rIL_projectionUG59_16_16_5_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_projectionUG59_16_16_5_1 : cFastB 16 16 5 75 16 16 = 72 := by decide +kernel
private theorem root_projectionUG59_16_16_5_1 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem cm_projectionUG59_16_16_5_1 : buildCMid 16 16 5 75 (nmin (59 + 1) 16) 0 = cML_projectionUG59_16_16_5_1 := by decide +kernel
private theorem rl_projectionUG59_16_16_5_1 : buildRInf 1 72 200 1 = rIL_projectionUG59_16_16_5_1 := by decide +kernel
private theorem projectionUG59_16_16_5_1_0 : pluckerChunk 59 16 16 5 75 1 8 cML_projectionUG59_16_16_5_1 rIL_projectionUG59_16_16_5_1 72 26 65 0 0 = (54537, 294696) := by decide +kernel
private theorem projectionUG59_16_16_5_1_1 : pluckerChunk 59 16 16 5 75 1 8 cML_projectionUG59_16_16_5_1 rIL_projectionUG59_16_16_5_1 72 26 39 54537 294696 = (106870, 1448665) := by decide +kernel
private theorem projectionUG59_16_16_5_1_2 : pluckerChunk 59 16 16 5 75 1 8 cML_projectionUG59_16_16_5_1 rIL_projectionUG59_16_16_5_1 72 26 13 106870 1448665 = (115410, 1812953) := by decide +kernel
private theorem projectionUG59_16_16_5_1_3 : pluckerChunk 59 16 16 5 75 1 8 cML_projectionUG59_16_16_5_1 rIL_projectionUG59_16_16_5_1 72 13 0 115410 1812953 = (115410, 1812953) := by decide +kernel
theorem projectionUG59_16_16_5_1 : pluckerUGFast 59 16 16 5 75 1 = (115410, 1812953) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG59_16_16_5_1 root_projectionUG59_16_16_5_1 cm_projectionUG59_16_16_5_1 rl_projectionUG59_16_16_5_1
  rw [show 16 + 75 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_5_1_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_5_1_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_5_1_2]
  exact projectionUG59_16_16_5_1_3
private def cML_projectionUG59_16_16_5_2 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 62, 66, 69, 71]
private def rIL_projectionUG59_16_16_5_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63]
private theorem cMF_projectionUG59_16_16_5_2 : cFastB 16 16 5 75 16 16 = 72 := by decide +kernel
private theorem root_projectionUG59_16_16_5_2 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem cm_projectionUG59_16_16_5_2 : buildCMid 16 16 5 75 (nmin (59 + 1) 16) 0 = cML_projectionUG59_16_16_5_2 := by decide +kernel
private theorem rl_projectionUG59_16_16_5_2 : buildRInf 2 72 200 1 = rIL_projectionUG59_16_16_5_2 := by decide +kernel
private theorem projectionUG59_16_16_5_2_0 : pluckerChunk 59 16 16 5 75 2 8 cML_projectionUG59_16_16_5_2 rIL_projectionUG59_16_16_5_2 72 26 65 0 0 = (53043, 353211) := by decide +kernel
private theorem projectionUG59_16_16_5_2_1 : pluckerChunk 59 16 16 5 75 2 8 cML_projectionUG59_16_16_5_2 rIL_projectionUG59_16_16_5_2 72 26 39 53043 353211 = (101715, 1516659) := by decide +kernel
private theorem projectionUG59_16_16_5_2_2 : pluckerChunk 59 16 16 5 75 2 8 cML_projectionUG59_16_16_5_2 rIL_projectionUG59_16_16_5_2 72 26 13 101715 1516659 = (108189, 1802248) := by decide +kernel
private theorem projectionUG59_16_16_5_2_3 : pluckerChunk 59 16 16 5 75 2 8 cML_projectionUG59_16_16_5_2 rIL_projectionUG59_16_16_5_2 72 13 0 108189 1802248 = (108189, 1802248) := by decide +kernel
theorem projectionUG59_16_16_5_2 : pluckerUGFast 59 16 16 5 75 2 = (108189, 1802248) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG59_16_16_5_2 root_projectionUG59_16_16_5_2 cm_projectionUG59_16_16_5_2 rl_projectionUG59_16_16_5_2
  rw [show 16 + 75 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_5_2_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_5_2_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_5_2_2]
  exact projectionUG59_16_16_5_2_3
private def cML_projectionUG59_16_16_5_6 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 62, 66, 69, 71]
private def rIL_projectionUG59_16_16_5_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69]
private theorem cMF_projectionUG59_16_16_5_6 : cFastB 16 16 5 75 16 16 = 72 := by decide +kernel
private theorem root_projectionUG59_16_16_5_6 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem cm_projectionUG59_16_16_5_6 : buildCMid 16 16 5 75 (nmin (59 + 1) 16) 0 = cML_projectionUG59_16_16_5_6 := by decide +kernel
private theorem rl_projectionUG59_16_16_5_6 : buildRInf 6 72 200 1 = rIL_projectionUG59_16_16_5_6 := by decide +kernel
private theorem projectionUG59_16_16_5_6_0 : pluckerChunk 59 16 16 5 75 6 8 cML_projectionUG59_16_16_5_6 rIL_projectionUG59_16_16_5_6 72 26 65 0 0 = (47782, 532019) := by decide +kernel
private theorem projectionUG59_16_16_5_6_1 : pluckerChunk 59 16 16 5 75 6 8 cML_projectionUG59_16_16_5_6 rIL_projectionUG59_16_16_5_6 72 26 39 47782 532019 = (86366, 1646015) := by decide +kernel
private theorem projectionUG59_16_16_5_6_2 : pluckerChunk 59 16 16 5 75 6 8 cML_projectionUG59_16_16_5_6 rIL_projectionUG59_16_16_5_6 72 26 13 86366 1646015 = (88658, 1756827) := by decide +kernel
private theorem projectionUG59_16_16_5_6_3 : pluckerChunk 59 16 16 5 75 6 8 cML_projectionUG59_16_16_5_6 rIL_projectionUG59_16_16_5_6 72 13 0 88658 1756827 = (88658, 1756827) := by decide +kernel
theorem projectionUG59_16_16_5_6 : pluckerUGFast 59 16 16 5 75 6 = (88658, 1756827) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG59_16_16_5_6 root_projectionUG59_16_16_5_6 cm_projectionUG59_16_16_5_6 rl_projectionUG59_16_16_5_6
  rw [show 16 + 75 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_5_6_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_5_6_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_5_6_2]
  exact projectionUG59_16_16_5_6_3
theorem projectionStats59_16_16_6 : triStatsFast 59 16 16 6 = (4004, 133595, 40054) := by decide +kernel

private theorem projectionRank43_59_16_16_6_0 : triRankChunk 43 16 16 6 60 0 0 = 51625 := by decide +kernel
theorem projectionRank43_59_16_16_6 : triRankFastB 43 59 16 16 6 = 51625 := by
  apply triRankFastB_of_chunk
  exact projectionRank43_59_16_16_6_0
private def cML_projectionUG59_16_16_6_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_projectionUG59_16_16_6_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_projectionUG59_16_16_6_0 : cFastB 16 16 6 75 16 16 = 77 := by decide +kernel
private theorem root_projectionUG59_16_16_6_0 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_projectionUG59_16_16_6_0 : buildCMid 16 16 6 75 (nmin (59 + 1) 16) 0 = cML_projectionUG59_16_16_6_0 := by decide +kernel
private theorem rl_projectionUG59_16_16_6_0 : buildRInf 0 77 200 1 = rIL_projectionUG59_16_16_6_0 := by decide +kernel
private theorem projectionUG59_16_16_6_0_0 : pluckerChunk 59 16 16 6 75 0 8 cML_projectionUG59_16_16_6_0 rIL_projectionUG59_16_16_6_0 77 26 65 0 0 = (59206, 231531) := by decide +kernel
private theorem projectionUG59_16_16_6_0_1 : pluckerChunk 59 16 16 6 75 0 8 cML_projectionUG59_16_16_6_0 rIL_projectionUG59_16_16_6_0 77 26 39 59206 231531 = (120689, 1425842) := by decide +kernel
private theorem projectionUG59_16_16_6_0_2 : pluckerChunk 59 16 16 6 75 0 8 cML_projectionUG59_16_16_6_0 rIL_projectionUG59_16_16_6_0 77 26 13 120689 1425842 = (133445, 1943848) := by decide +kernel
private theorem projectionUG59_16_16_6_0_3 : pluckerChunk 59 16 16 6 75 0 8 cML_projectionUG59_16_16_6_0 rIL_projectionUG59_16_16_6_0 77 13 0 133445 1943848 = (133445, 1943848) := by decide +kernel
theorem projectionUG59_16_16_6_0 : pluckerUGFast 59 16 16 6 75 0 = (133445, 1943848) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG59_16_16_6_0 root_projectionUG59_16_16_6_0 cm_projectionUG59_16_16_6_0 rl_projectionUG59_16_16_6_0
  rw [show 16 + 75 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_6_0_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_6_0_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_6_0_2]
  exact projectionUG59_16_16_6_0_3
private def cML_projectionUG59_16_16_6_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_projectionUG59_16_16_6_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_projectionUG59_16_16_6_1 : cFastB 16 16 6 75 16 16 = 77 := by decide +kernel
private theorem root_projectionUG59_16_16_6_1 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_projectionUG59_16_16_6_1 : buildCMid 16 16 6 75 (nmin (59 + 1) 16) 0 = cML_projectionUG59_16_16_6_1 := by decide +kernel
private theorem rl_projectionUG59_16_16_6_1 : buildRInf 1 77 200 1 = rIL_projectionUG59_16_16_6_1 := by decide +kernel
private theorem projectionUG59_16_16_6_1_0 : pluckerChunk 59 16 16 6 75 1 8 cML_projectionUG59_16_16_6_1 rIL_projectionUG59_16_16_6_1 77 26 65 0 0 = (57539, 301447) := by decide +kernel
private theorem projectionUG59_16_16_6_1_1 : pluckerChunk 59 16 16 6 75 1 8 cML_projectionUG59_16_16_6_1 rIL_projectionUG59_16_16_6_1 77 26 39 57539 301447 = (114227, 1530751) := by decide +kernel
private theorem projectionUG59_16_16_6_1_2 : pluckerChunk 59 16 16 6 75 1 8 cML_projectionUG59_16_16_6_1 rIL_projectionUG59_16_16_6_1 77 26 13 114227 1530751 = (123817, 1936777) := by decide +kernel
private theorem projectionUG59_16_16_6_1_3 : pluckerChunk 59 16 16 6 75 1 8 cML_projectionUG59_16_16_6_1 rIL_projectionUG59_16_16_6_1 77 13 0 123817 1936777 = (123817, 1936777) := by decide +kernel
theorem projectionUG59_16_16_6_1 : pluckerUGFast 59 16 16 6 75 1 = (123817, 1936777) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG59_16_16_6_1 root_projectionUG59_16_16_6_1 cm_projectionUG59_16_16_6_1 rl_projectionUG59_16_16_6_1
  rw [show 16 + 75 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_6_1_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_6_1_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_6_1_2]
  exact projectionUG59_16_16_6_1_3
private def cML_projectionUG59_16_16_6_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_projectionUG59_16_16_6_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72]
private theorem cMF_projectionUG59_16_16_6_2 : cFastB 16 16 6 75 16 16 = 77 := by decide +kernel
private theorem root_projectionUG59_16_16_6_2 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_projectionUG59_16_16_6_2 : buildCMid 16 16 6 75 (nmin (59 + 1) 16) 0 = cML_projectionUG59_16_16_6_2 := by decide +kernel
private theorem rl_projectionUG59_16_16_6_2 : buildRInf 2 77 200 1 = rIL_projectionUG59_16_16_6_2 := by decide +kernel
private theorem projectionUG59_16_16_6_2_0 : pluckerChunk 59 16 16 6 75 2 8 cML_projectionUG59_16_16_6_2 rIL_projectionUG59_16_16_6_2 77 26 65 0 0 = (55961, 363789) := by decide +kernel
private theorem projectionUG59_16_16_6_2_1 : pluckerChunk 59 16 16 6 75 2 8 cML_projectionUG59_16_16_6_2 rIL_projectionUG59_16_16_6_2 77 26 39 55961 363789 = (108728, 1605952) := by decide +kernel
private theorem projectionUG59_16_16_6_2_2 : pluckerChunk 59 16 16 6 75 2 8 cML_projectionUG59_16_16_6_2 rIL_projectionUG59_16_16_6_2 77 26 13 108728 1605952 = (116057, 1926806) := by decide +kernel
private theorem projectionUG59_16_16_6_2_3 : pluckerChunk 59 16 16 6 75 2 8 cML_projectionUG59_16_16_6_2 rIL_projectionUG59_16_16_6_2 77 13 0 116057 1926806 = (116057, 1926806) := by decide +kernel
theorem projectionUG59_16_16_6_2 : pluckerUGFast 59 16 16 6 75 2 = (116057, 1926806) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG59_16_16_6_2 root_projectionUG59_16_16_6_2 cm_projectionUG59_16_16_6_2 rl_projectionUG59_16_16_6_2
  rw [show 16 + 75 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_6_2_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_6_2_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_6_2_2]
  exact projectionUG59_16_16_6_2_3
private def cML_projectionUG59_16_16_6_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_projectionUG59_16_16_6_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem cMF_projectionUG59_16_16_6_5 : cFastB 16 16 6 75 16 16 = 77 := by decide +kernel
private theorem root_projectionUG59_16_16_6_5 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_projectionUG59_16_16_6_5 : buildCMid 16 16 6 75 (nmin (59 + 1) 16) 0 = cML_projectionUG59_16_16_6_5 := by decide +kernel
private theorem rl_projectionUG59_16_16_6_5 : buildRInf 5 77 200 1 = rIL_projectionUG59_16_16_6_5 := by decide +kernel
private theorem projectionUG59_16_16_6_5_0 : pluckerChunk 59 16 16 6 75 5 8 cML_projectionUG59_16_16_6_5 rIL_projectionUG59_16_16_6_5 77 26 65 0 0 = (51684, 514250) := by decide +kernel
private theorem projectionUG59_16_16_6_5_1 : pluckerChunk 59 16 16 6 75 5 8 cML_projectionUG59_16_16_6_5 rIL_projectionUG59_16_16_6_5 77 26 39 51684 514250 = (95741, 1729659) := by decide +kernel
private theorem projectionUG59_16_16_6_5_2 : pluckerChunk 59 16 16 6 75 5 8 cML_projectionUG59_16_16_6_5 rIL_projectionUG59_16_16_6_5 77 26 13 95741 1729659 = (99130, 1889344) := by decide +kernel
private theorem projectionUG59_16_16_6_5_3 : pluckerChunk 59 16 16 6 75 5 8 cML_projectionUG59_16_16_6_5 rIL_projectionUG59_16_16_6_5 77 13 0 99130 1889344 = (99130, 1889344) := by decide +kernel
theorem projectionUG59_16_16_6_5 : pluckerUGFast 59 16 16 6 75 5 = (99130, 1889344) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG59_16_16_6_5 root_projectionUG59_16_16_6_5 cm_projectionUG59_16_16_6_5 rl_projectionUG59_16_16_6_5
  rw [show 16 + 75 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_6_5_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_6_5_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_6_5_2]
  exact projectionUG59_16_16_6_5_3
private def cML_projectionUG59_16_16_6_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_projectionUG59_16_16_6_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69]
private theorem cMF_projectionUG59_16_16_6_6 : cFastB 16 16 6 75 16 16 = 77 := by decide +kernel
private theorem root_projectionUG59_16_16_6_6 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_projectionUG59_16_16_6_6 : buildCMid 16 16 6 75 (nmin (59 + 1) 16) 0 = cML_projectionUG59_16_16_6_6 := by decide +kernel
private theorem rl_projectionUG59_16_16_6_6 : buildRInf 6 77 200 1 = rIL_projectionUG59_16_16_6_6 := by decide +kernel
private theorem projectionUG59_16_16_6_6_0 : pluckerChunk 59 16 16 6 75 6 8 cML_projectionUG59_16_16_6_6 rIL_projectionUG59_16_16_6_6 77 26 65 0 0 = (50388, 554567) := by decide +kernel
private theorem projectionUG59_16_16_6_6_1 : pluckerChunk 59 16 16 6 75 6 8 cML_projectionUG59_16_16_6_6 rIL_projectionUG59_16_16_6_6 77 26 39 50388 554567 = (92157, 1749748) := by decide +kernel
private theorem projectionUG59_16_16_6_6_2 : pluckerChunk 59 16 16 6 75 6 8 cML_projectionUG59_16_16_6_6 rIL_projectionUG59_16_16_6_6 77 26 13 92157 1749748 = (94779, 1875694) := by decide +kernel
private theorem projectionUG59_16_16_6_6_3 : pluckerChunk 59 16 16 6 75 6 8 cML_projectionUG59_16_16_6_6 rIL_projectionUG59_16_16_6_6 77 13 0 94779 1875694 = (94779, 1875694) := by decide +kernel
theorem projectionUG59_16_16_6_6 : pluckerUGFast 59 16 16 6 75 6 = (94779, 1875694) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG59_16_16_6_6 root_projectionUG59_16_16_6_6 cm_projectionUG59_16_16_6_6 rl_projectionUG59_16_16_6_6
  rw [show 16 + 75 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_6_6_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_6_6_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_16_16_6_6_2]
  exact projectionUG59_16_16_6_6_3
theorem projectionStats59_17_17_6 : triStatsFast 59 17 17 6 = (4326, 145334, 45528) := by decide +kernel

private theorem projectionRank43_59_17_17_6_0 : triRankChunk 43 17 17 6 60 0 0 = 55258 := by decide +kernel
theorem projectionRank43_59_17_17_6 : triRankFastB 43 59 17 17 6 = 55258 := by
  apply triRankFastB_of_chunk
  exact projectionRank43_59_17_17_6_0
private def cML_projectionUG59_17_17_6_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_projectionUG59_17_17_6_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_projectionUG59_17_17_6_0 : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_projectionUG59_17_17_6_0 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_projectionUG59_17_17_6_0 : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_projectionUG59_17_17_6_0 := by decide +kernel
private theorem rl_projectionUG59_17_17_6_0 : buildRInf 0 84 200 1 = rIL_projectionUG59_17_17_6_0 := by decide +kernel
private theorem projectionUG59_17_17_6_0_0 : pluckerChunk 59 17 17 6 76 0 9 cML_projectionUG59_17_17_6_0 rIL_projectionUG59_17_17_6_0 84 26 67 0 0 = (62104, 232448) := by decide +kernel
private theorem projectionUG59_17_17_6_0_1 : pluckerChunk 59 17 17 6 76 0 9 cML_projectionUG59_17_17_6_0 rIL_projectionUG59_17_17_6_0 84 26 41 62104 232448 = (130234, 1492977) := by decide +kernel
private theorem projectionUG59_17_17_6_0_2 : pluckerChunk 59 17 17 6 76 0 9 cML_projectionUG59_17_17_6_0 rIL_projectionUG59_17_17_6_0 84 26 15 130234 1492977 = (144994, 2080789) := by decide +kernel
private theorem projectionUG59_17_17_6_0_3 : pluckerChunk 59 17 17 6 76 0 9 cML_projectionUG59_17_17_6_0 rIL_projectionUG59_17_17_6_0 84 15 0 144994 2080789 = (144994, 2080789) := by decide +kernel
theorem projectionUG59_17_17_6_0 : pluckerUGFast 59 17 17 6 76 0 = (144994, 2080789) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG59_17_17_6_0 root_projectionUG59_17_17_6_0 cm_projectionUG59_17_17_6_0 rl_projectionUG59_17_17_6_0
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_17_17_6_0_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_17_17_6_0_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_17_17_6_0_2]
  exact projectionUG59_17_17_6_0_3
private def cML_projectionUG59_17_17_6_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_projectionUG59_17_17_6_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem cMF_projectionUG59_17_17_6_1 : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_projectionUG59_17_17_6_1 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_projectionUG59_17_17_6_1 : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_projectionUG59_17_17_6_1 := by decide +kernel
private theorem rl_projectionUG59_17_17_6_1 : buildRInf 1 84 200 1 = rIL_projectionUG59_17_17_6_1 := by decide +kernel
private theorem projectionUG59_17_17_6_1_0 : pluckerChunk 59 17 17 6 76 1 9 cML_projectionUG59_17_17_6_1 rIL_projectionUG59_17_17_6_1 84 26 67 0 0 = (60433, 303158) := by decide +kernel
private theorem projectionUG59_17_17_6_1_1 : pluckerChunk 59 17 17 6 76 1 9 cML_projectionUG59_17_17_6_1 rIL_projectionUG59_17_17_6_1 84 26 41 60433 303158 = (123349, 1608311) := by decide +kernel
private theorem projectionUG59_17_17_6_1_2 : pluckerChunk 59 17 17 6 76 1 9 cML_projectionUG59_17_17_6_1 rIL_projectionUG59_17_17_6_1 84 26 15 123349 1608311 = (134535, 2073276) := by decide +kernel
private theorem projectionUG59_17_17_6_1_3 : pluckerChunk 59 17 17 6 76 1 9 cML_projectionUG59_17_17_6_1 rIL_projectionUG59_17_17_6_1 84 15 0 134535 2073276 = (134535, 2073276) := by decide +kernel
theorem projectionUG59_17_17_6_1 : pluckerUGFast 59 17 17 6 76 1 = (134535, 2073276) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG59_17_17_6_1 root_projectionUG59_17_17_6_1 cm_projectionUG59_17_17_6_1 rl_projectionUG59_17_17_6_1
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_17_17_6_1_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_17_17_6_1_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_17_17_6_1_2]
  exact projectionUG59_17_17_6_1_3
private def cML_projectionUG59_17_17_6_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_projectionUG59_17_17_6_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem cMF_projectionUG59_17_17_6_2 : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_projectionUG59_17_17_6_2 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_projectionUG59_17_17_6_2 : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_projectionUG59_17_17_6_2 := by decide +kernel
private theorem rl_projectionUG59_17_17_6_2 : buildRInf 2 84 200 1 = rIL_projectionUG59_17_17_6_2 := by decide +kernel
private theorem projectionUG59_17_17_6_2_0 : pluckerChunk 59 17 17 6 76 2 9 cML_projectionUG59_17_17_6_2 rIL_projectionUG59_17_17_6_2 84 26 67 0 0 = (58836, 366903) := by decide +kernel
private theorem projectionUG59_17_17_6_2_1 : pluckerChunk 59 17 17 6 76 2 9 cML_projectionUG59_17_17_6_2 rIL_projectionUG59_17_17_6_2 84 26 41 58836 366903 = (117409, 1692228) := by decide +kernel
private theorem projectionUG59_17_17_6_2_2 : pluckerChunk 59 17 17 6 76 2 9 cML_projectionUG59_17_17_6_2 rIL_projectionUG59_17_17_6_2 84 26 15 117409 1692228 = (125992, 2061644) := by decide +kernel
private theorem projectionUG59_17_17_6_2_3 : pluckerChunk 59 17 17 6 76 2 9 cML_projectionUG59_17_17_6_2 rIL_projectionUG59_17_17_6_2 84 15 0 125992 2061644 = (125992, 2061644) := by decide +kernel
theorem projectionUG59_17_17_6_2 : pluckerUGFast 59 17 17 6 76 2 = (125992, 2061644) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG59_17_17_6_2 root_projectionUG59_17_17_6_2 cm_projectionUG59_17_17_6_2 rl_projectionUG59_17_17_6_2
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_17_17_6_2_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_17_17_6_2_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_17_17_6_2_2]
  exact projectionUG59_17_17_6_2_3
private def cML_projectionUG59_17_17_6_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_projectionUG59_17_17_6_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80]
private theorem cMF_projectionUG59_17_17_6_4 : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_projectionUG59_17_17_6_4 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_projectionUG59_17_17_6_4 : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_projectionUG59_17_17_6_4 := by decide +kernel
private theorem rl_projectionUG59_17_17_6_4 : buildRInf 4 84 200 1 = rIL_projectionUG59_17_17_6_4 := by decide +kernel
private theorem projectionUG59_17_17_6_4_0 : pluckerChunk 59 17 17 6 76 4 9 cML_projectionUG59_17_17_6_4 rIL_projectionUG59_17_17_6_4 84 26 67 0 0 = (55835, 476705) := by decide +kernel
private theorem projectionUG59_17_17_6_4_1 : pluckerChunk 59 17 17 6 76 4 9 cML_projectionUG59_17_17_6_4 rIL_projectionUG59_17_17_6_4 84 26 41 55835 476705 = (107549, 1799455) := by decide +kernel
private theorem projectionUG59_17_17_6_4_2 : pluckerChunk 59 17 17 6 76 4 9 cML_projectionUG59_17_17_6_4 rIL_projectionUG59_17_17_6_4 84 26 15 107549 1799455 = (112724, 2034622) := by decide +kernel
private theorem projectionUG59_17_17_6_4_3 : pluckerChunk 59 17 17 6 76 4 9 cML_projectionUG59_17_17_6_4 rIL_projectionUG59_17_17_6_4 84 15 0 112724 2034622 = (112724, 2034622) := by decide +kernel
theorem projectionUG59_17_17_6_4 : pluckerUGFast 59 17 17 6 76 4 = (112724, 2034622) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG59_17_17_6_4 root_projectionUG59_17_17_6_4 cm_projectionUG59_17_17_6_4 rl_projectionUG59_17_17_6_4
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_17_17_6_4_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_17_17_6_4_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_17_17_6_4_2]
  exact projectionUG59_17_17_6_4_3
private def cML_projectionUG59_17_17_6_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_projectionUG59_17_17_6_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem cMF_projectionUG59_17_17_6_5 : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_projectionUG59_17_17_6_5 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_projectionUG59_17_17_6_5 : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_projectionUG59_17_17_6_5 := by decide +kernel
private theorem rl_projectionUG59_17_17_6_5 : buildRInf 5 84 200 1 = rIL_projectionUG59_17_17_6_5 := by decide +kernel
private theorem projectionUG59_17_17_6_5_0 : pluckerChunk 59 17 17 6 76 5 9 cML_projectionUG59_17_17_6_5 rIL_projectionUG59_17_17_6_5 84 26 67 0 0 = (54416, 524182) := by decide +kernel
private theorem projectionUG59_17_17_6_5_1 : pluckerChunk 59 17 17 6 76 5 9 cML_projectionUG59_17_17_6_5 rIL_projectionUG59_17_17_6_5 84 26 41 54416 524182 = (103296, 1832944) := by decide +kernel
private theorem projectionUG59_17_17_6_5_2 : pluckerChunk 59 17 17 6 76 5 9 cML_projectionUG59_17_17_6_5 rIL_projectionUG59_17_17_6_5 84 26 15 103296 1832944 = (107322, 2020042) := by decide +kernel
private theorem projectionUG59_17_17_6_5_3 : pluckerChunk 59 17 17 6 76 5 9 cML_projectionUG59_17_17_6_5 rIL_projectionUG59_17_17_6_5 84 15 0 107322 2020042 = (107322, 2020042) := by decide +kernel
theorem projectionUG59_17_17_6_5 : pluckerUGFast 59 17 17 6 76 5 = (107322, 2020042) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG59_17_17_6_5 root_projectionUG59_17_17_6_5 cm_projectionUG59_17_17_6_5 rl_projectionUG59_17_17_6_5
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_17_17_6_5_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_17_17_6_5_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_17_17_6_5_2]
  exact projectionUG59_17_17_6_5_3
private def cML_projectionUG59_17_17_6_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_projectionUG59_17_17_6_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81]
private theorem cMF_projectionUG59_17_17_6_6 : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_projectionUG59_17_17_6_6 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_projectionUG59_17_17_6_6 : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_projectionUG59_17_17_6_6 := by decide +kernel
private theorem rl_projectionUG59_17_17_6_6 : buildRInf 6 84 200 1 = rIL_projectionUG59_17_17_6_6 := by decide +kernel
private theorem projectionUG59_17_17_6_6_0 : pluckerChunk 59 17 17 6 76 6 9 cML_projectionUG59_17_17_6_6 rIL_projectionUG59_17_17_6_6 84 26 67 0 0 = (53042, 567437) := by decide +kernel
private theorem projectionUG59_17_17_6_6_1 : pluckerChunk 59 17 17 6 76 6 9 cML_projectionUG59_17_17_6_6 rIL_projectionUG59_17_17_6_6 84 26 41 53042 567437 = (99348, 1856829) := by decide +kernel
private theorem projectionUG59_17_17_6_6_2 : pluckerChunk 59 17 17 6 76 6 9 cML_projectionUG59_17_17_6_6 rIL_projectionUG59_17_17_6_6 84 26 15 99348 1856829 = (102468, 2004806) := by decide +kernel
private theorem projectionUG59_17_17_6_6_3 : pluckerChunk 59 17 17 6 76 6 9 cML_projectionUG59_17_17_6_6 rIL_projectionUG59_17_17_6_6 84 15 0 102468 2004806 = (102468, 2004806) := by decide +kernel
theorem projectionUG59_17_17_6_6 : pluckerUGFast 59 17 17 6 76 6 = (102468, 2004806) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG59_17_17_6_6 root_projectionUG59_17_17_6_6 cm_projectionUG59_17_17_6_6 rl_projectionUG59_17_17_6_6
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_17_17_6_6_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_17_17_6_6_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG59_17_17_6_6_2]
  exact projectionUG59_17_17_6_6_3

end Koala7000.MiddleBanks
