import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part19
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats45_13_13_5 : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel

private theorem projectionRank33_45_13_13_5_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
theorem projectionRank33_45_13_13_5 : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact projectionRank33_45_13_13_5_0
private def cML_projectionUG45_13_13_5_0 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_projectionUG45_13_13_5_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_projectionUG45_13_13_5_0 : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_projectionUG45_13_13_5_0 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_projectionUG45_13_13_5_0 : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_projectionUG45_13_13_5_0 := by decide +kernel
private theorem rl_projectionUG45_13_13_5_0 : buildRInf 0 54 200 1 = rIL_projectionUG45_13_13_5_0 := by decide +kernel
private theorem projectionUG45_13_13_5_0_0 : pluckerChunk 45 13 13 5 58 0 7 cML_projectionUG45_13_13_5_0 rIL_projectionUG45_13_13_5_0 54 26 45 0 0 = (33396, 156656) := by decide +kernel
private theorem projectionUG45_13_13_5_0_1 : pluckerChunk 45 13 13 5 58 0 7 cML_projectionUG45_13_13_5_0 rIL_projectionUG45_13_13_5_0 54 26 19 33396 156656 = (54302, 592623) := by decide +kernel
private theorem projectionUG45_13_13_5_0_2 : pluckerChunk 45 13 13 5 58 0 7 cML_projectionUG45_13_13_5_0 rIL_projectionUG45_13_13_5_0 54 19 0 54302 592623 = (54628, 605457) := by decide +kernel
theorem projectionUG45_13_13_5_0 : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG45_13_13_5_0 root_projectionUG45_13_13_5_0 cm_projectionUG45_13_13_5_0 rl_projectionUG45_13_13_5_0
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, projectionUG45_13_13_5_0_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, projectionUG45_13_13_5_0_1]
  exact projectionUG45_13_13_5_0_2
theorem projectionStats47_13_13_5 : triStatsFast 47 13 13 5 = (2241, 59688, 18199) := by decide +kernel

private theorem projectionRank34_47_13_13_5_0 : triRankChunk 34 13 13 5 48 0 0 = 22665 := by decide +kernel
theorem projectionRank34_47_13_13_5 : triRankFastB 34 47 13 13 5 = 22665 := by
  apply triRankFastB_of_chunk
  exact projectionRank34_47_13_13_5_0
private def cML_projectionUG47_13_13_5_0 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_projectionUG47_13_13_5_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_projectionUG47_13_13_5_0 : cFastB 13 13 5 60 13 13 = 54 := by decide +kernel
private theorem root_projectionUG47_13_13_5_0 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_projectionUG47_13_13_5_0 : buildCMid 13 13 5 60 (nmin (47 + 1) 13) 0 = cML_projectionUG47_13_13_5_0 := by decide +kernel
private theorem rl_projectionUG47_13_13_5_0 : buildRInf 0 54 200 1 = rIL_projectionUG47_13_13_5_0 := by decide +kernel
private theorem projectionUG47_13_13_5_0_0 : pluckerChunk 47 13 13 5 60 0 7 cML_projectionUG47_13_13_5_0 rIL_projectionUG47_13_13_5_0 54 26 47 0 0 = (35302, 166186) := by decide +kernel
private theorem projectionUG47_13_13_5_0_1 : pluckerChunk 47 13 13 5 60 0 7 cML_projectionUG47_13_13_5_0 rIL_projectionUG47_13_13_5_0 54 26 21 35302 166186 = (58960, 669347) := by decide +kernel
private theorem projectionUG47_13_13_5_0_2 : pluckerChunk 47 13 13 5 60 0 7 cML_projectionUG47_13_13_5_0 rIL_projectionUG47_13_13_5_0 54 21 0 58960 669347 = (59648, 696734) := by decide +kernel
theorem projectionUG47_13_13_5_0 : pluckerUGFast 47 13 13 5 60 0 = (59648, 696734) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG47_13_13_5_0 root_projectionUG47_13_13_5_0 cm_projectionUG47_13_13_5_0 rl_projectionUG47_13_13_5_0
  rw [show 13 + 60 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, projectionUG47_13_13_5_0_0]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, projectionUG47_13_13_5_0_1]
  exact projectionUG47_13_13_5_0_2
private def cML_projectionUG47_13_13_5_1 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_projectionUG47_13_13_5_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem cMF_projectionUG47_13_13_5_1 : cFastB 13 13 5 60 13 13 = 54 := by decide +kernel
private theorem root_projectionUG47_13_13_5_1 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_projectionUG47_13_13_5_1 : buildCMid 13 13 5 60 (nmin (47 + 1) 13) 0 = cML_projectionUG47_13_13_5_1 := by decide +kernel
private theorem rl_projectionUG47_13_13_5_1 : buildRInf 1 54 200 1 = rIL_projectionUG47_13_13_5_1 := by decide +kernel
private theorem projectionUG47_13_13_5_1_0 : pluckerChunk 47 13 13 5 60 1 7 cML_projectionUG47_13_13_5_1 rIL_projectionUG47_13_13_5_1 54 26 47 0 0 = (33784, 209140) := by decide +kernel
private theorem projectionUG47_13_13_5_1_1 : pluckerChunk 47 13 13 5 60 1 7 cML_projectionUG47_13_13_5_1 rIL_projectionUG47_13_13_5_1 54 26 21 33784 209140 = (54234, 682389) := by decide +kernel
private theorem projectionUG47_13_13_5_1_2 : pluckerChunk 47 13 13 5 60 1 7 cML_projectionUG47_13_13_5_1 rIL_projectionUG47_13_13_5_1 54 21 0 54234 682389 = (54489, 693045) := by decide +kernel
theorem projectionUG47_13_13_5_1 : pluckerUGFast 47 13 13 5 60 1 = (54489, 693045) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG47_13_13_5_1 root_projectionUG47_13_13_5_1 cm_projectionUG47_13_13_5_1 rl_projectionUG47_13_13_5_1
  rw [show 13 + 60 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, projectionUG47_13_13_5_1_0]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, projectionUG47_13_13_5_1_1]
  exact projectionUG47_13_13_5_1_2
private def cML_projectionUG47_13_13_5_4 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_projectionUG47_13_13_5_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51]
private theorem cMF_projectionUG47_13_13_5_4 : cFastB 13 13 5 60 13 13 = 54 := by decide +kernel
private theorem root_projectionUG47_13_13_5_4 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_projectionUG47_13_13_5_4 : buildCMid 13 13 5 60 (nmin (47 + 1) 13) 0 = cML_projectionUG47_13_13_5_4 := by decide +kernel
private theorem rl_projectionUG47_13_13_5_4 : buildRInf 4 54 200 1 = rIL_projectionUG47_13_13_5_4 := by decide +kernel
private theorem projectionUG47_13_13_5_4_0 : pluckerChunk 47 13 13 5 60 4 7 cML_projectionUG47_13_13_5_4 rIL_projectionUG47_13_13_5_4 54 26 47 0 0 = (30096, 297052) := by decide +kernel
private theorem projectionUG47_13_13_5_4_1 : pluckerChunk 47 13 13 5 60 4 7 cML_projectionUG47_13_13_5_4 rIL_projectionUG47_13_13_5_4 54 26 21 30096 297052 = (44375, 676469) := by decide +kernel
private theorem projectionUG47_13_13_5_4_2 : pluckerChunk 47 13 13 5 60 4 7 cML_projectionUG47_13_13_5_4 rIL_projectionUG47_13_13_5_4 54 21 0 44375 676469 = (44375, 676469) := by decide +kernel
theorem projectionUG47_13_13_5_4 : pluckerUGFast 47 13 13 5 60 4 = (44375, 676469) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG47_13_13_5_4 root_projectionUG47_13_13_5_4 cm_projectionUG47_13_13_5_4 rl_projectionUG47_13_13_5_4
  rw [show 13 + 60 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, projectionUG47_13_13_5_4_0]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, projectionUG47_13_13_5_4_1]
  exact projectionUG47_13_13_5_4_2
theorem projectionStats49_14_14_5 : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel

private theorem projectionRank36_49_14_14_5_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
theorem projectionRank36_49_14_14_5 : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact projectionRank36_49_14_14_5_0
private def cML_projectionUG49_14_14_5_0 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_projectionUG49_14_14_5_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_projectionUG49_14_14_5_0 : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_projectionUG49_14_14_5_0 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_projectionUG49_14_14_5_0 : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_projectionUG49_14_14_5_0 := by decide +kernel
private theorem rl_projectionUG49_14_14_5_0 : buildRInf 0 60 200 1 = rIL_projectionUG49_14_14_5_0 := by decide +kernel
private theorem projectionUG49_14_14_5_0_0 : pluckerChunk 49 14 14 5 63 0 7 cML_projectionUG49_14_14_5_0 rIL_projectionUG49_14_14_5_0 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem projectionUG49_14_14_5_0_1 : pluckerChunk 49 14 14 5 63 0 7 cML_projectionUG49_14_14_5_0 rIL_projectionUG49_14_14_5_0 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem projectionUG49_14_14_5_0_2 : pluckerChunk 49 14 14 5 63 0 7 cML_projectionUG49_14_14_5_0 rIL_projectionUG49_14_14_5_0 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
theorem projectionUG49_14_14_5_0 : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG49_14_14_5_0 root_projectionUG49_14_14_5_0 cm_projectionUG49_14_14_5_0 rl_projectionUG49_14_14_5_0
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, projectionUG49_14_14_5_0_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, projectionUG49_14_14_5_0_1]
  exact projectionUG49_14_14_5_0_2
private def cML_projectionUG49_14_14_5_1 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_projectionUG49_14_14_5_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem cMF_projectionUG49_14_14_5_1 : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_projectionUG49_14_14_5_1 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_projectionUG49_14_14_5_1 : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_projectionUG49_14_14_5_1 := by decide +kernel
private theorem rl_projectionUG49_14_14_5_1 : buildRInf 1 60 200 1 = rIL_projectionUG49_14_14_5_1 := by decide +kernel
private theorem projectionUG49_14_14_5_1_0 : pluckerChunk 49 14 14 5 63 1 7 cML_projectionUG49_14_14_5_1 rIL_projectionUG49_14_14_5_1 60 26 51 0 0 = (38402, 225891) := by decide +kernel
private theorem projectionUG49_14_14_5_1_1 : pluckerChunk 49 14 14 5 63 1 7 cML_projectionUG49_14_14_5_1 rIL_projectionUG49_14_14_5_1 60 26 25 38402 225891 = (64963, 828344) := by decide +kernel
private theorem projectionUG49_14_14_5_1_2 : pluckerChunk 49 14 14 5 63 1 7 cML_projectionUG49_14_14_5_1 rIL_projectionUG49_14_14_5_1 60 25 0 64963 828344 = (65757, 861247) := by decide +kernel
theorem projectionUG49_14_14_5_1 : pluckerUGFast 49 14 14 5 63 1 = (65757, 861247) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG49_14_14_5_1 root_projectionUG49_14_14_5_1 cm_projectionUG49_14_14_5_1 rl_projectionUG49_14_14_5_1
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, projectionUG49_14_14_5_1_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, projectionUG49_14_14_5_1_1]
  exact projectionUG49_14_14_5_1_2
theorem projectionStats49_15_15_6 : triStatsFast 49 15 15 6 = (2975, 83615, 28000) := by decide +kernel

private theorem projectionRank36_49_15_15_6_0 : triRankChunk 36 15 15 6 50 0 0 = 31933 := by decide +kernel
theorem projectionRank36_49_15_15_6 : triRankFastB 36 49 15 15 6 = 31933 := by
  apply triRankFastB_of_chunk
  exact projectionRank36_49_15_15_6_0
private def cML_projectionUG49_15_15_6_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_projectionUG49_15_15_6_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_projectionUG49_15_15_6_0 : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem root_projectionUG49_15_15_6_0 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_projectionUG49_15_15_6_0 : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_projectionUG49_15_15_6_0 := by decide +kernel
private theorem rl_projectionUG49_15_15_6_0 : buildRInf 0 70 200 1 = rIL_projectionUG49_15_15_6_0 := by decide +kernel
private theorem projectionUG49_15_15_6_0_0 : pluckerChunk 49 15 15 6 64 0 8 cML_projectionUG49_15_15_6_0 rIL_projectionUG49_15_15_6_0 70 26 53 0 0 = (44507, 181936) := by decide +kernel
private theorem projectionUG49_15_15_6_0_1 : pluckerChunk 49 15 15 6 64 0 8 cML_projectionUG49_15_15_6_0 rIL_projectionUG49_15_15_6_0 70 26 27 44507 181936 = (81238, 896705) := by decide +kernel
private theorem projectionUG49_15_15_6_0_2 : pluckerChunk 49 15 15 6 64 0 8 cML_projectionUG49_15_15_6_0 rIL_projectionUG49_15_15_6_0 70 26 1 81238 896705 = (83574, 986505) := by decide +kernel
private theorem projectionUG49_15_15_6_0_3 : pluckerChunk 49 15 15 6 64 0 8 cML_projectionUG49_15_15_6_0 rIL_projectionUG49_15_15_6_0 70 1 0 83574 986505 = (83574, 986505) := by decide +kernel
theorem projectionUG49_15_15_6_0 : pluckerUGFast 49 15 15 6 64 0 = (83574, 986505) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG49_15_15_6_0 root_projectionUG49_15_15_6_0 cm_projectionUG49_15_15_6_0 rl_projectionUG49_15_15_6_0
  rw [show 15 + 64 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, projectionUG49_15_15_6_0_0]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, projectionUG49_15_15_6_0_1]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, projectionUG49_15_15_6_0_2]
  exact projectionUG49_15_15_6_0_3
private def cML_projectionUG49_15_15_6_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_projectionUG49_15_15_6_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_projectionUG49_15_15_6_1 : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem root_projectionUG49_15_15_6_1 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_projectionUG49_15_15_6_1 : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_projectionUG49_15_15_6_1 := by decide +kernel
private theorem rl_projectionUG49_15_15_6_1 : buildRInf 1 70 200 1 = rIL_projectionUG49_15_15_6_1 := by decide +kernel
private theorem projectionUG49_15_15_6_1_0 : pluckerChunk 49 15 15 6 64 1 8 cML_projectionUG49_15_15_6_1 rIL_projectionUG49_15_15_6_1 70 26 53 0 0 = (42855, 233986) := by decide +kernel
private theorem projectionUG49_15_15_6_1_1 : pluckerChunk 49 15 15 6 64 1 8 cML_projectionUG49_15_15_6_1 rIL_projectionUG49_15_15_6_1 70 26 27 42855 233986 = (75265, 931360) := by decide +kernel
private theorem projectionUG49_15_15_6_1_2 : pluckerChunk 49 15 15 6 64 1 8 cML_projectionUG49_15_15_6_1 rIL_projectionUG49_15_15_6_1 70 26 1 75265 931360 = (76510, 981611) := by decide +kernel
private theorem projectionUG49_15_15_6_1_3 : pluckerChunk 49 15 15 6 64 1 8 cML_projectionUG49_15_15_6_1 rIL_projectionUG49_15_15_6_1 70 1 0 76510 981611 = (76510, 981611) := by decide +kernel
theorem projectionUG49_15_15_6_1 : pluckerUGFast 49 15 15 6 64 1 = (76510, 981611) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG49_15_15_6_1 root_projectionUG49_15_15_6_1 cm_projectionUG49_15_15_6_1 rl_projectionUG49_15_15_6_1
  rw [show 15 + 64 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, projectionUG49_15_15_6_1_0]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, projectionUG49_15_15_6_1_1]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, projectionUG49_15_15_6_1_2]
  exact projectionUG49_15_15_6_1_3

end Koala7000.MiddleBanks
