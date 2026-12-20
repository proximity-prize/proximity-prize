import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part8
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats68_20_20_7 : triStatsFast 68 20 20 7 = (6608, 256508, 81844) := by decide +kernel

private theorem projectionRank50_68_20_20_7_0 : triRankChunk 50 20 20 7 69 0 0 = 98699 := by decide +kernel
theorem projectionRank50_68_20_20_7 : triRankFastB 50 68 20 20 7 = 98699 := by
  apply triRankFastB_of_chunk
  exact projectionRank50_68_20_20_7_0
private def cML_projectionUG68_20_20_7_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_projectionUG68_20_20_7_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem cMF_projectionUG68_20_20_7_0 : cFastB 20 20 7 88 20 20 = 112 := by decide +kernel
private theorem root_projectionUG68_20_20_7_0 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_projectionUG68_20_20_7_0 : buildCMid 20 20 7 88 (nmin (68 + 1) 20) 0 = cML_projectionUG68_20_20_7_0 := by decide +kernel
private theorem rl_projectionUG68_20_20_7_0 : buildRInf 0 112 200 1 = rIL_projectionUG68_20_20_7_0 := by decide +kernel
private theorem projectionUG68_20_20_7_0_0 : pluckerChunk 68 20 20 7 88 0 10 cML_projectionUG68_20_20_7_0 rIL_projectionUG68_20_20_7_0 112 26 82 0 0 = (85102, 279443) := by decide +kernel
private theorem projectionUG68_20_20_7_0_1 : pluckerChunk 68 20 20 7 88 0 10 cML_projectionUG68_20_20_7_0 rIL_projectionUG68_20_20_7_0 112 26 56 85102 279443 = (206882, 2223403) := by decide +kernel
private theorem projectionUG68_20_20_7_0_2 : pluckerChunk 68 20 20 7 88 0 10 cML_projectionUG68_20_20_7_0 rIL_projectionUG68_20_20_7_0 112 26 30 206882 2223403 = (254159, 4084657) := by decide +kernel
private theorem projectionUG68_20_20_7_0_3 : pluckerChunk 68 20 20 7 88 0 10 cML_projectionUG68_20_20_7_0 rIL_projectionUG68_20_20_7_0 112 26 4 254159 4084657 = (255789, 4180227) := by decide +kernel
private theorem projectionUG68_20_20_7_0_4 : pluckerChunk 68 20 20 7 88 0 10 cML_projectionUG68_20_20_7_0 rIL_projectionUG68_20_20_7_0 112 4 0 255789 4180227 = (255789, 4180227) := by decide +kernel
theorem projectionUG68_20_20_7_0 : pluckerUGFast 68 20 20 7 88 0 = (255789, 4180227) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG68_20_20_7_0 root_projectionUG68_20_20_7_0 cm_projectionUG68_20_20_7_0 rl_projectionUG68_20_20_7_0
  rw [show 20 + 88 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_0_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_0_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_0_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_0_3]
  exact projectionUG68_20_20_7_0_4
private def cML_projectionUG68_20_20_7_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_projectionUG68_20_20_7_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_projectionUG68_20_20_7_1 : cFastB 20 20 7 88 20 20 = 112 := by decide +kernel
private theorem root_projectionUG68_20_20_7_1 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_projectionUG68_20_20_7_1 : buildCMid 20 20 7 88 (nmin (68 + 1) 20) 0 = cML_projectionUG68_20_20_7_1 := by decide +kernel
private theorem rl_projectionUG68_20_20_7_1 : buildRInf 1 112 200 1 = rIL_projectionUG68_20_20_7_1 := by decide +kernel
private theorem projectionUG68_20_20_7_1_0 : pluckerChunk 68 20 20 7 88 1 10 cML_projectionUG68_20_20_7_1 rIL_projectionUG68_20_20_7_1 112 26 82 0 0 = (83391, 368893) := by decide +kernel
private theorem projectionUG68_20_20_7_1_1 : pluckerChunk 68 20 20 7 88 1 10 cML_projectionUG68_20_20_7_1 rIL_projectionUG68_20_20_7_1 112 26 56 83391 368893 = (198394, 2457791) := by decide +kernel
private theorem projectionUG68_20_20_7_1_2 : pluckerChunk 68 20 20 7 88 1 10 cML_projectionUG68_20_20_7_1 rIL_projectionUG68_20_20_7_1 112 26 30 198394 2457791 = (238707, 4127655) := by decide +kernel
private theorem projectionUG68_20_20_7_1_3 : pluckerChunk 68 20 20 7 88 1 10 cML_projectionUG68_20_20_7_1 rIL_projectionUG68_20_20_7_1 112 26 4 238707 4127655 = (239383, 4168787) := by decide +kernel
private theorem projectionUG68_20_20_7_1_4 : pluckerChunk 68 20 20 7 88 1 10 cML_projectionUG68_20_20_7_1 rIL_projectionUG68_20_20_7_1 112 4 0 239383 4168787 = (239383, 4168787) := by decide +kernel
theorem projectionUG68_20_20_7_1 : pluckerUGFast 68 20 20 7 88 1 = (239383, 4168787) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG68_20_20_7_1 root_projectionUG68_20_20_7_1 cm_projectionUG68_20_20_7_1 rl_projectionUG68_20_20_7_1
  rw [show 20 + 88 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_1_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_1_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_1_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_1_3]
  exact projectionUG68_20_20_7_1_4
private def cML_projectionUG68_20_20_7_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_projectionUG68_20_20_7_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem cMF_projectionUG68_20_20_7_2 : cFastB 20 20 7 88 20 20 = 112 := by decide +kernel
private theorem root_projectionUG68_20_20_7_2 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_projectionUG68_20_20_7_2 : buildCMid 20 20 7 88 (nmin (68 + 1) 20) 0 = cML_projectionUG68_20_20_7_2 := by decide +kernel
private theorem rl_projectionUG68_20_20_7_2 : buildRInf 2 112 200 1 = rIL_projectionUG68_20_20_7_2 := by decide +kernel
private theorem projectionUG68_20_20_7_2_0 : pluckerChunk 68 20 20 7 88 2 10 cML_projectionUG68_20_20_7_2 rIL_projectionUG68_20_20_7_2 112 26 82 0 0 = (81718, 452684) := by decide +kernel
private theorem projectionUG68_20_20_7_2_1 : pluckerChunk 68 20 20 7 88 2 10 cML_projectionUG68_20_20_7_2 rIL_projectionUG68_20_20_7_2 112 26 56 81718 452684 = (190822, 2646261) := by decide +kernel
private theorem projectionUG68_20_20_7_2_2 : pluckerChunk 68 20 20 7 88 2 10 cML_projectionUG68_20_20_7_2 rIL_projectionUG68_20_20_7_2 112 26 30 190822 2646261 = (225354, 4135402) := by decide +kernel
private theorem projectionUG68_20_20_7_2_3 : pluckerChunk 68 20 20 7 88 2 10 cML_projectionUG68_20_20_7_2 rIL_projectionUG68_20_20_7_2 112 26 4 225354 4135402 = (225563, 4148580) := by decide +kernel
private theorem projectionUG68_20_20_7_2_4 : pluckerChunk 68 20 20 7 88 2 10 cML_projectionUG68_20_20_7_2 rIL_projectionUG68_20_20_7_2 112 4 0 225563 4148580 = (225563, 4148580) := by decide +kernel
theorem projectionUG68_20_20_7_2 : pluckerUGFast 68 20 20 7 88 2 = (225563, 4148580) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG68_20_20_7_2 root_projectionUG68_20_20_7_2 cm_projectionUG68_20_20_7_2 rl_projectionUG68_20_20_7_2
  rw [show 20 + 88 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_2_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_2_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_2_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_2_3]
  exact projectionUG68_20_20_7_2_4
private def cML_projectionUG68_20_20_7_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_projectionUG68_20_20_7_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102]
private theorem cMF_projectionUG68_20_20_7_4 : cFastB 20 20 7 88 20 20 = 112 := by decide +kernel
private theorem root_projectionUG68_20_20_7_4 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_projectionUG68_20_20_7_4 : buildCMid 20 20 7 88 (nmin (68 + 1) 20) 0 = cML_projectionUG68_20_20_7_4 := by decide +kernel
private theorem rl_projectionUG68_20_20_7_4 : buildRInf 4 112 200 1 = rIL_projectionUG68_20_20_7_4 := by decide +kernel
private theorem projectionUG68_20_20_7_4_0 : pluckerChunk 68 20 20 7 88 4 10 cML_projectionUG68_20_20_7_4 rIL_projectionUG68_20_20_7_4 112 26 82 0 0 = (78483, 604259) := by decide +kernel
private theorem projectionUG68_20_20_7_4_1 : pluckerChunk 68 20 20 7 88 4 10 cML_projectionUG68_20_20_7_4 rIL_projectionUG68_20_20_7_4 112 26 56 78483 604259 = (177944, 2922804) := by decide +kernel
private theorem projectionUG68_20_20_7_4_2 : pluckerChunk 68 20 20 7 88 4 10 cML_projectionUG68_20_20_7_4 rIL_projectionUG68_20_20_7_4 112 26 30 177944 2922804 = (203779, 4102135) := by decide +kernel
private theorem projectionUG68_20_20_7_4_3 : pluckerChunk 68 20 20 7 88 4 10 cML_projectionUG68_20_20_7_4 rIL_projectionUG68_20_20_7_4 112 26 4 203779 4102135 = (203779, 4102135) := by decide +kernel
private theorem projectionUG68_20_20_7_4_4 : pluckerChunk 68 20 20 7 88 4 10 cML_projectionUG68_20_20_7_4 rIL_projectionUG68_20_20_7_4 112 4 0 203779 4102135 = (203779, 4102135) := by decide +kernel
theorem projectionUG68_20_20_7_4 : pluckerUGFast 68 20 20 7 88 4 = (203779, 4102135) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG68_20_20_7_4 root_projectionUG68_20_20_7_4 cm_projectionUG68_20_20_7_4 rl_projectionUG68_20_20_7_4
  rw [show 20 + 88 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_4_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_4_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_4_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_4_3]
  exact projectionUG68_20_20_7_4_4
private def cML_projectionUG68_20_20_7_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_projectionUG68_20_20_7_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106]
private theorem cMF_projectionUG68_20_20_7_6 : cFastB 20 20 7 88 20 20 = 112 := by decide +kernel
private theorem root_projectionUG68_20_20_7_6 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_projectionUG68_20_20_7_6 : buildCMid 20 20 7 88 (nmin (68 + 1) 20) 0 = cML_projectionUG68_20_20_7_6 := by decide +kernel
private theorem rl_projectionUG68_20_20_7_6 : buildRInf 6 112 200 1 = rIL_projectionUG68_20_20_7_6 := by decide +kernel
private theorem projectionUG68_20_20_7_6_0 : pluckerChunk 68 20 20 7 88 6 10 cML_projectionUG68_20_20_7_6 rIL_projectionUG68_20_20_7_6 112 26 82 0 0 = (75332, 738886) := by decide +kernel
private theorem projectionUG68_20_20_7_6_1 : pluckerChunk 68 20 20 7 88 6 10 cML_projectionUG68_20_20_7_6 rIL_projectionUG68_20_20_7_6 112 26 56 75332 738886 = (167060, 3113440) := by decide +kernel
private theorem projectionUG68_20_20_7_6_2 : pluckerChunk 68 20 20 7 88 6 10 cML_projectionUG68_20_20_7_6 rIL_projectionUG68_20_20_7_6 112 26 30 167060 3113440 = (186807, 4053063) := by decide +kernel
private theorem projectionUG68_20_20_7_6_3 : pluckerChunk 68 20 20 7 88 6 10 cML_projectionUG68_20_20_7_6 rIL_projectionUG68_20_20_7_6 112 26 4 186807 4053063 = (186807, 4053063) := by decide +kernel
private theorem projectionUG68_20_20_7_6_4 : pluckerChunk 68 20 20 7 88 6 10 cML_projectionUG68_20_20_7_6 rIL_projectionUG68_20_20_7_6 112 4 0 186807 4053063 = (186807, 4053063) := by decide +kernel
theorem projectionUG68_20_20_7_6 : pluckerUGFast 68 20 20 7 88 6 = (186807, 4053063) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG68_20_20_7_6 root_projectionUG68_20_20_7_6 cm_projectionUG68_20_20_7_6 rl_projectionUG68_20_20_7_6
  rw [show 20 + 88 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_6_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_6_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_6_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_6_3]
  exact projectionUG68_20_20_7_6_4
private def cML_projectionUG68_20_20_7_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_projectionUG68_20_20_7_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98]
private theorem cMF_projectionUG68_20_20_7_7 : cFastB 20 20 7 88 20 20 = 112 := by decide +kernel
private theorem root_projectionUG68_20_20_7_7 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_projectionUG68_20_20_7_7 : buildCMid 20 20 7 88 (nmin (68 + 1) 20) 0 = cML_projectionUG68_20_20_7_7 := by decide +kernel
private theorem rl_projectionUG68_20_20_7_7 : buildRInf 7 112 200 1 = rIL_projectionUG68_20_20_7_7 := by decide +kernel
private theorem projectionUG68_20_20_7_7_0 : pluckerChunk 68 20 20 7 88 7 10 cML_projectionUG68_20_20_7_7 rIL_projectionUG68_20_20_7_7 112 26 82 0 0 = (73784, 800254) := by decide +kernel
private theorem projectionUG68_20_20_7_7_1 : pluckerChunk 68 20 20 7 88 7 10 cML_projectionUG68_20_20_7_7 rIL_projectionUG68_20_20_7_7 112 26 56 73784 800254 = (162054, 3185910) := by decide +kernel
private theorem projectionUG68_20_20_7_7_2 : pluckerChunk 68 20 20 7 88 7 10 cML_projectionUG68_20_20_7_7 rIL_projectionUG68_20_20_7_7 112 26 30 162054 3185910 = (179358, 4024189) := by decide +kernel
private theorem projectionUG68_20_20_7_7_3 : pluckerChunk 68 20 20 7 88 7 10 cML_projectionUG68_20_20_7_7 rIL_projectionUG68_20_20_7_7 112 26 4 179358 4024189 = (179358, 4024189) := by decide +kernel
private theorem projectionUG68_20_20_7_7_4 : pluckerChunk 68 20 20 7 88 7 10 cML_projectionUG68_20_20_7_7 rIL_projectionUG68_20_20_7_7 112 4 0 179358 4024189 = (179358, 4024189) := by decide +kernel
theorem projectionUG68_20_20_7_7 : pluckerUGFast 68 20 20 7 88 7 = (179358, 4024189) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG68_20_20_7_7 root_projectionUG68_20_20_7_7 cm_projectionUG68_20_20_7_7 rl_projectionUG68_20_20_7_7
  rw [show 20 + 88 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_7_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_7_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_7_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, projectionUG68_20_20_7_7_3]
  exact projectionUG68_20_20_7_7_4
theorem projectionStats69_19_19_6 : triStatsFast 69 19 19 6 = (5929, 231721, 68740) := by decide +kernel

private theorem projectionRank50_69_19_19_6_0 : triRankChunk 50 19 19 6 70 0 0 = 87906 := by decide +kernel
theorem projectionRank50_69_19_19_6 : triRankFastB 50 69 19 19 6 = 87906 := by
  apply triRankFastB_of_chunk
  exact projectionRank50_69_19_19_6_0
private def cML_projectionUG69_19_19_6_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 83, 88, 92, 95, 97]
private def rIL_projectionUG69_19_19_6_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem cMF_projectionUG69_19_19_6_1 : cFastB 19 19 6 88 19 19 = 98 := by decide +kernel
private theorem root_projectionUG69_19_19_6_1 : Nat.sqrt 98 = 9 := by decide +kernel
private theorem cm_projectionUG69_19_19_6_1 : buildCMid 19 19 6 88 (nmin (69 + 1) 19) 0 = cML_projectionUG69_19_19_6_1 := by decide +kernel
private theorem rl_projectionUG69_19_19_6_1 : buildRInf 1 98 200 1 = rIL_projectionUG69_19_19_6_1 := by decide +kernel
private theorem projectionUG69_19_19_6_1_0 : pluckerChunk 69 19 19 6 88 1 9 cML_projectionUG69_19_19_6_1 rIL_projectionUG69_19_19_6_1 98 26 81 0 0 = (78898, 370654) := by decide +kernel
private theorem projectionUG69_19_19_6_1_1 : pluckerChunk 69 19 19 6 88 1 9 cML_projectionUG69_19_19_6_1 rIL_projectionUG69_19_19_6_1 98 26 55 78898 370654 = (180012, 2337955) := by decide +kernel
private theorem projectionUG69_19_19_6_1_2 : pluckerChunk 69 19 19 6 88 1 9 cML_projectionUG69_19_19_6_1 rIL_projectionUG69_19_19_6_1 98 26 29 180012 2337955 = (215475, 3858143) := by decide +kernel
private theorem projectionUG69_19_19_6_1_3 : pluckerChunk 69 19 19 6 88 1 9 cML_projectionUG69_19_19_6_1 rIL_projectionUG69_19_19_6_1 98 26 3 215475 3858143 = (216017, 3891915) := by decide +kernel
private theorem projectionUG69_19_19_6_1_4 : pluckerChunk 69 19 19 6 88 1 9 cML_projectionUG69_19_19_6_1 rIL_projectionUG69_19_19_6_1 98 3 0 216017 3891915 = (216017, 3891915) := by decide +kernel
theorem projectionUG69_19_19_6_1 : pluckerUGFast 69 19 19 6 88 1 = (216017, 3891915) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG69_19_19_6_1 root_projectionUG69_19_19_6_1 cm_projectionUG69_19_19_6_1 rl_projectionUG69_19_19_6_1
  rw [show 19 + 88 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG69_19_19_6_1_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG69_19_19_6_1_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG69_19_19_6_1_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG69_19_19_6_1_3]
  exact projectionUG69_19_19_6_1_4
private def cML_projectionUG69_19_19_6_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 83, 88, 92, 95, 97]
private def rIL_projectionUG69_19_19_6_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem cMF_projectionUG69_19_19_6_6 : cFastB 19 19 6 88 19 19 = 98 := by decide +kernel
private theorem root_projectionUG69_19_19_6_6 : Nat.sqrt 98 = 9 := by decide +kernel
private theorem cm_projectionUG69_19_19_6_6 : buildCMid 19 19 6 88 (nmin (69 + 1) 19) 0 = cML_projectionUG69_19_19_6_6 := by decide +kernel
private theorem rl_projectionUG69_19_19_6_6 : buildRInf 6 98 200 1 = rIL_projectionUG69_19_19_6_6 := by decide +kernel
private theorem projectionUG69_19_19_6_6_0 : pluckerChunk 69 19 19 6 88 6 9 cML_projectionUG69_19_19_6_6 rIL_projectionUG69_19_19_6_6 98 26 81 0 0 = (71246, 725579) := by decide +kernel
private theorem projectionUG69_19_19_6_6_1 : pluckerChunk 69 19 19 6 88 6 9 cML_projectionUG69_19_19_6_6 rIL_projectionUG69_19_19_6_6 98 26 55 71246 725579 = (152444, 2921474) := by decide +kernel
private theorem projectionUG69_19_19_6_6_2 : pluckerChunk 69 19 19 6 88 6 9 cML_projectionUG69_19_19_6_6 rIL_projectionUG69_19_19_6_6 98 26 29 152444 2921474 = (170311, 3793114) := by decide +kernel
private theorem projectionUG69_19_19_6_6_3 : pluckerChunk 69 19 19 6 88 6 9 cML_projectionUG69_19_19_6_6 rIL_projectionUG69_19_19_6_6 98 26 3 170311 3793114 = (170311, 3793114) := by decide +kernel
private theorem projectionUG69_19_19_6_6_4 : pluckerChunk 69 19 19 6 88 6 9 cML_projectionUG69_19_19_6_6 rIL_projectionUG69_19_19_6_6 98 3 0 170311 3793114 = (170311, 3793114) := by decide +kernel
theorem projectionUG69_19_19_6_6 : pluckerUGFast 69 19 19 6 88 6 = (170311, 3793114) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG69_19_19_6_6 root_projectionUG69_19_19_6_6 cm_projectionUG69_19_19_6_6 rl_projectionUG69_19_19_6_6
  rw [show 19 + 88 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG69_19_19_6_6_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG69_19_19_6_6_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG69_19_19_6_6_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG69_19_19_6_6_3]
  exact projectionUG69_19_19_6_6_4
theorem projectionStats69_22_22_10 : triStatsFast 69 22 22 10 = (8437, 335764, 118580) := by decide +kernel

private theorem projectionRank51_69_22_22_10_0 : triRankChunk 51 22 22 10 70 0 0 = 127480 := by decide +kernel
theorem projectionRank51_69_22_22_10 : triRankFastB 51 69 22 22 10 = 127480 := by
  apply triRankFastB_of_chunk
  exact projectionRank51_69_22_22_10_0
private def cML_projectionUG69_22_22_10_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 98, 107, 115, 122, 128, 133, 137, 140, 142]
private def rIL_projectionUG69_22_22_10_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132]
private theorem cMF_projectionUG69_22_22_10_0 : cFastB 22 22 10 91 22 22 = 143 := by decide +kernel
private theorem root_projectionUG69_22_22_10_0 : Nat.sqrt 143 = 11 := by decide +kernel
private theorem cm_projectionUG69_22_22_10_0 : buildCMid 22 22 10 91 (nmin (69 + 1) 22) 0 = cML_projectionUG69_22_22_10_0 := by decide +kernel
private theorem rl_projectionUG69_22_22_10_0 : buildRInf 0 143 200 1 = rIL_projectionUG69_22_22_10_0 := by decide +kernel
private theorem projectionUG69_22_22_10_0_0 : pluckerChunk 69 22 22 10 91 0 11 cML_projectionUG69_22_22_10_0 rIL_projectionUG69_22_22_10_0 143 26 87 0 0 = (95917, 285845) := by decide +kernel
private theorem projectionUG69_22_22_10_0_1 : pluckerChunk 69 22 22 10 91 0 11 cML_projectionUG69_22_22_10_0 rIL_projectionUG69_22_22_10_0 143 26 61 95917 285845 = (260480, 2540047) := by decide +kernel
private theorem projectionUG69_22_22_10_0_2 : pluckerChunk 69 22 22 10 91 0 11 cML_projectionUG69_22_22_10_0 rIL_projectionUG69_22_22_10_0 143 26 35 260480 2540047 = (331179, 5149473) := by decide +kernel
private theorem projectionUG69_22_22_10_0_3 : pluckerChunk 69 22 22 10 91 0 11 cML_projectionUG69_22_22_10_0 rIL_projectionUG69_22_22_10_0 143 26 9 331179 5149473 = (335764, 5407763) := by decide +kernel
private theorem projectionUG69_22_22_10_0_4 : pluckerChunk 69 22 22 10 91 0 11 cML_projectionUG69_22_22_10_0 rIL_projectionUG69_22_22_10_0 143 9 0 335764 5407763 = (335764, 5407763) := by decide +kernel
theorem projectionUG69_22_22_10_0 : pluckerUGFast 69 22 22 10 91 0 = (335764, 5407763) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG69_22_22_10_0 root_projectionUG69_22_22_10_0 cm_projectionUG69_22_22_10_0 rl_projectionUG69_22_22_10_0
  rw [show 22 + 91 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, projectionUG69_22_22_10_0_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, projectionUG69_22_22_10_0_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, projectionUG69_22_22_10_0_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, projectionUG69_22_22_10_0_3]
  exact projectionUG69_22_22_10_0_4
private def cML_projectionUG69_22_22_10_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 98, 107, 115, 122, 128, 133, 137, 140, 142]
private def rIL_projectionUG69_22_22_10_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem cMF_projectionUG69_22_22_10_1 : cFastB 22 22 10 91 22 22 = 143 := by decide +kernel
private theorem root_projectionUG69_22_22_10_1 : Nat.sqrt 143 = 11 := by decide +kernel
private theorem cm_projectionUG69_22_22_10_1 : buildCMid 22 22 10 91 (nmin (69 + 1) 22) 0 = cML_projectionUG69_22_22_10_1 := by decide +kernel
private theorem rl_projectionUG69_22_22_10_1 : buildRInf 1 143 200 1 = rIL_projectionUG69_22_22_10_1 := by decide +kernel
private theorem projectionUG69_22_22_10_1_0 : pluckerChunk 69 22 22 10 91 1 11 cML_projectionUG69_22_22_10_1 rIL_projectionUG69_22_22_10_1 143 26 87 0 0 = (94188, 378928) := by decide +kernel
private theorem projectionUG69_22_22_10_1_1 : pluckerChunk 69 22 22 10 91 1 11 cML_projectionUG69_22_22_10_1 rIL_projectionUG69_22_22_10_1 143 26 61 94188 378928 = (250402, 2846098) := by decide +kernel
private theorem projectionUG69_22_22_10_1_2 : pluckerChunk 69 22 22 10 91 1 11 cML_projectionUG69_22_22_10_1 rIL_projectionUG69_22_22_10_1 143 26 35 250402 2846098 = (311852, 5249239) := by decide +kernel
private theorem projectionUG69_22_22_10_1_3 : pluckerChunk 69 22 22 10 91 1 11 cML_projectionUG69_22_22_10_1 rIL_projectionUG69_22_22_10_1 143 26 9 311852 5249239 = (314329, 5393926) := by decide +kernel
private theorem projectionUG69_22_22_10_1_4 : pluckerChunk 69 22 22 10 91 1 11 cML_projectionUG69_22_22_10_1 rIL_projectionUG69_22_22_10_1 143 9 0 314329 5393926 = (314329, 5393926) := by decide +kernel
theorem projectionUG69_22_22_10_1 : pluckerUGFast 69 22 22 10 91 1 = (314329, 5393926) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG69_22_22_10_1 root_projectionUG69_22_22_10_1 cm_projectionUG69_22_22_10_1 rl_projectionUG69_22_22_10_1
  rw [show 22 + 91 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, projectionUG69_22_22_10_1_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, projectionUG69_22_22_10_1_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, projectionUG69_22_22_10_1_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, projectionUG69_22_22_10_1_3]
  exact projectionUG69_22_22_10_1_4
private def cML_projectionUG69_22_22_10_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 98, 107, 115, 122, 128, 133, 137, 140, 142]
private def rIL_projectionUG69_22_22_10_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138]
private theorem cMF_projectionUG69_22_22_10_3 : cFastB 22 22 10 91 22 22 = 143 := by decide +kernel
private theorem root_projectionUG69_22_22_10_3 : Nat.sqrt 143 = 11 := by decide +kernel
private theorem cm_projectionUG69_22_22_10_3 : buildCMid 22 22 10 91 (nmin (69 + 1) 22) 0 = cML_projectionUG69_22_22_10_3 := by decide +kernel
private theorem rl_projectionUG69_22_22_10_3 : buildRInf 3 143 200 1 = rIL_projectionUG69_22_22_10_3 := by decide +kernel
private theorem projectionUG69_22_22_10_3_0 : pluckerChunk 69 22 22 10 91 3 11 cML_projectionUG69_22_22_10_3 rIL_projectionUG69_22_22_10_3 143 26 87 0 0 = (90733, 554291) := by decide +kernel
private theorem projectionUG69_22_22_10_3_1 : pluckerChunk 69 22 22 10 91 3 11 cML_projectionUG69_22_22_10_3 rIL_projectionUG69_22_22_10_3 143 26 61 90733 554291 = (232836, 3312123) := by decide +kernel
private theorem projectionUG69_22_22_10_3_2 : pluckerChunk 69 22 22 10 91 3 11 cML_projectionUG69_22_22_10_3 rIL_projectionUG69_22_22_10_3 143 26 35 232836 3312123 = (279799, 5308914) := by decide +kernel
private theorem projectionUG69_22_22_10_3_3 : pluckerChunk 69 22 22 10 91 3 11 cML_projectionUG69_22_22_10_3 rIL_projectionUG69_22_22_10_3 143 26 9 279799 5308914 = (280313, 5340982) := by decide +kernel
private theorem projectionUG69_22_22_10_3_4 : pluckerChunk 69 22 22 10 91 3 11 cML_projectionUG69_22_22_10_3 rIL_projectionUG69_22_22_10_3 143 9 0 280313 5340982 = (280313, 5340982) := by decide +kernel
theorem projectionUG69_22_22_10_3 : pluckerUGFast 69 22 22 10 91 3 = (280313, 5340982) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG69_22_22_10_3 root_projectionUG69_22_22_10_3 cm_projectionUG69_22_22_10_3 rl_projectionUG69_22_22_10_3
  rw [show 22 + 91 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, projectionUG69_22_22_10_3_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, projectionUG69_22_22_10_3_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, projectionUG69_22_22_10_3_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, projectionUG69_22_22_10_3_3]
  exact projectionUG69_22_22_10_3_4
theorem projectionStats70_20_20_7 : triStatsFast 70 20 20 7 = (6832, 272076, 84700) := by decide +kernel

private theorem projectionRank51_70_20_20_7_0 : triRankChunk 51 20 20 7 70 1 0 = 103241 := by decide +kernel
private theorem projectionRank51_70_20_20_7_1 : triRankChunk 51 20 20 7 1 0 103241 = 103292 := by decide +kernel
theorem projectionRank51_70_20_20_7 : triRankFastB 51 70 20 20 7 = 103292 := by
  apply triRankFastB_of_chunk
  rw [show 70 + 1 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, projectionRank51_70_20_20_7_0]
  exact projectionRank51_70_20_20_7_1
private def cML_projectionUG70_20_20_7_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_projectionUG70_20_20_7_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem cMF_projectionUG70_20_20_7_0 : cFastB 20 20 7 90 20 20 = 112 := by decide +kernel
private theorem root_projectionUG70_20_20_7_0 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_projectionUG70_20_20_7_0 : buildCMid 20 20 7 90 (nmin (70 + 1) 20) 0 = cML_projectionUG70_20_20_7_0 := by decide +kernel
private theorem rl_projectionUG70_20_20_7_0 : buildRInf 0 112 200 1 = rIL_projectionUG70_20_20_7_0 := by decide +kernel
private theorem projectionUG70_20_20_7_0_0 : pluckerChunk 70 20 20 7 90 0 10 cML_projectionUG70_20_20_7_0 rIL_projectionUG70_20_20_7_0 112 26 84 0 0 = (88070, 289167) := by decide +kernel
private theorem projectionUG70_20_20_7_0_1 : pluckerChunk 70 20 20 7 90 0 10 cML_projectionUG70_20_20_7_0 rIL_projectionUG70_20_20_7_0 112 26 58 88070 289167 = (215674, 2333183) := by decide +kernel
private theorem projectionUG70_20_20_7_0_2 : pluckerChunk 70 20 20 7 90 0 10 cML_projectionUG70_20_20_7_0 rIL_projectionUG70_20_20_7_0 112 26 32 215674 2333183 = (268610, 4435045) := by decide +kernel
private theorem projectionUG70_20_20_7_0_3 : pluckerChunk 70 20 20 7 90 0 10 cML_projectionUG70_20_20_7_0 rIL_projectionUG70_20_20_7_0 112 26 6 268610 4435045 = (271331, 4595715) := by decide +kernel
private theorem projectionUG70_20_20_7_0_4 : pluckerChunk 70 20 20 7 90 0 10 cML_projectionUG70_20_20_7_0 rIL_projectionUG70_20_20_7_0 112 6 0 271331 4595715 = (271331, 4595715) := by decide +kernel
theorem projectionUG70_20_20_7_0 : pluckerUGFast 70 20 20 7 90 0 = (271331, 4595715) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG70_20_20_7_0 root_projectionUG70_20_20_7_0 cm_projectionUG70_20_20_7_0 rl_projectionUG70_20_20_7_0
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, projectionUG70_20_20_7_0_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, projectionUG70_20_20_7_0_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, projectionUG70_20_20_7_0_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, projectionUG70_20_20_7_0_3]
  exact projectionUG70_20_20_7_0_4
private def cML_projectionUG70_20_20_7_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_projectionUG70_20_20_7_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem cMF_projectionUG70_20_20_7_2 : cFastB 20 20 7 90 20 20 = 112 := by decide +kernel
private theorem root_projectionUG70_20_20_7_2 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_projectionUG70_20_20_7_2 : buildCMid 20 20 7 90 (nmin (70 + 1) 20) 0 = cML_projectionUG70_20_20_7_2 := by decide +kernel
private theorem rl_projectionUG70_20_20_7_2 : buildRInf 2 112 200 1 = rIL_projectionUG70_20_20_7_2 := by decide +kernel
private theorem projectionUG70_20_20_7_2_0 : pluckerChunk 70 20 20 7 90 2 10 cML_projectionUG70_20_20_7_2 rIL_projectionUG70_20_20_7_2 112 26 84 0 0 = (84686, 469176) := by decide +kernel
private theorem projectionUG70_20_20_7_2_1 : pluckerChunk 70 20 20 7 90 2 10 cML_projectionUG70_20_20_7_2 rIL_projectionUG70_20_20_7_2 112 26 58 84686 469176 = (199614, 2788161) := by decide +kernel
private theorem projectionUG70_20_20_7_2_2 : pluckerChunk 70 20 20 7 90 2 10 cML_projectionUG70_20_20_7_2 rIL_projectionUG70_20_20_7_2 112 26 32 199614 2788161 = (239503, 4526989) := by decide +kernel
private theorem projectionUG70_20_20_7_2_3 : pluckerChunk 70 20 20 7 90 2 10 cML_projectionUG70_20_20_7_2 rIL_projectionUG70_20_20_7_2 112 26 6 239503 4526989 = (240073, 4563012) := by decide +kernel
private theorem projectionUG70_20_20_7_2_4 : pluckerChunk 70 20 20 7 90 2 10 cML_projectionUG70_20_20_7_2 rIL_projectionUG70_20_20_7_2 112 6 0 240073 4563012 = (240073, 4563012) := by decide +kernel
theorem projectionUG70_20_20_7_2 : pluckerUGFast 70 20 20 7 90 2 = (240073, 4563012) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG70_20_20_7_2 root_projectionUG70_20_20_7_2 cm_projectionUG70_20_20_7_2 rl_projectionUG70_20_20_7_2
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, projectionUG70_20_20_7_2_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, projectionUG70_20_20_7_2_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, projectionUG70_20_20_7_2_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, projectionUG70_20_20_7_2_3]
  exact projectionUG70_20_20_7_2_4
private def cML_projectionUG70_20_20_7_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_projectionUG70_20_20_7_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103]
private theorem cMF_projectionUG70_20_20_7_3 : cFastB 20 20 7 90 20 20 = 112 := by decide +kernel
private theorem root_projectionUG70_20_20_7_3 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_projectionUG70_20_20_7_3 : buildCMid 20 20 7 90 (nmin (70 + 1) 20) 0 = cML_projectionUG70_20_20_7_3 := by decide +kernel
private theorem rl_projectionUG70_20_20_7_3 : buildRInf 3 112 200 1 = rIL_projectionUG70_20_20_7_3 := by decide +kernel
private theorem projectionUG70_20_20_7_3_0 : pluckerChunk 70 20 20 7 90 3 10 cML_projectionUG70_20_20_7_3 rIL_projectionUG70_20_20_7_3 112 26 84 0 0 = (83057, 550462) := by decide +kernel
private theorem projectionUG70_20_20_7_3_1 : pluckerChunk 70 20 20 7 90 3 10 cML_projectionUG70_20_20_7_3 rIL_projectionUG70_20_20_7_3 112 26 58 83057 550462 = (192870, 2953318) := by decide +kernel
private theorem projectionUG70_20_20_7_3_2 : pluckerChunk 70 20 20 7 90 3 10 cML_projectionUG70_20_20_7_3 rIL_projectionUG70_20_20_7_3 112 26 32 192870 2953318 = (227823, 4527008) := by decide +kernel
private theorem projectionUG70_20_20_7_3_3 : pluckerChunk 70 20 20 7 90 3 10 cML_projectionUG70_20_20_7_3 rIL_projectionUG70_20_20_7_3 112 26 6 227823 4527008 = (228019, 4539779) := by decide +kernel
private theorem projectionUG70_20_20_7_3_4 : pluckerChunk 70 20 20 7 90 3 10 cML_projectionUG70_20_20_7_3 rIL_projectionUG70_20_20_7_3 112 6 0 228019 4539779 = (228019, 4539779) := by decide +kernel
theorem projectionUG70_20_20_7_3 : pluckerUGFast 70 20 20 7 90 3 = (228019, 4539779) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG70_20_20_7_3 root_projectionUG70_20_20_7_3 cm_projectionUG70_20_20_7_3 rl_projectionUG70_20_20_7_3
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, projectionUG70_20_20_7_3_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, projectionUG70_20_20_7_3_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, projectionUG70_20_20_7_3_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, projectionUG70_20_20_7_3_3]
  exact projectionUG70_20_20_7_3_4
private def cML_projectionUG70_20_20_7_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_projectionUG70_20_20_7_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102]
private theorem cMF_projectionUG70_20_20_7_4 : cFastB 20 20 7 90 20 20 = 112 := by decide +kernel
private theorem root_projectionUG70_20_20_7_4 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_projectionUG70_20_20_7_4 : buildCMid 20 20 7 90 (nmin (70 + 1) 20) 0 = cML_projectionUG70_20_20_7_4 := by decide +kernel
private theorem rl_projectionUG70_20_20_7_4 : buildRInf 4 112 200 1 = rIL_projectionUG70_20_20_7_4 := by decide +kernel
private theorem projectionUG70_20_20_7_4_0 : pluckerChunk 70 20 20 7 90 4 10 cML_projectionUG70_20_20_7_4 rIL_projectionUG70_20_20_7_4 112 26 84 0 0 = (81451, 627221) := by decide +kernel
private theorem projectionUG70_20_20_7_4_1 : pluckerChunk 70 20 20 7 90 4 10 cML_projectionUG70_20_20_7_4 rIL_projectionUG70_20_20_7_4 112 26 58 81451 627221 = (186736, 3090460) := by decide +kernel
private theorem projectionUG70_20_20_7_4_2 : pluckerChunk 70 20 20 7 90 4 10 cML_projectionUG70_20_20_7_4 rIL_projectionUG70_20_20_7_4 112 26 32 186736 3090460 = (217494, 4512283) := by decide +kernel
private theorem projectionUG70_20_20_7_4_3 : pluckerChunk 70 20 20 7 90 4 10 cML_projectionUG70_20_20_7_4 rIL_projectionUG70_20_20_7_4 112 26 6 217494 4512283 = (217535, 4515039) := by decide +kernel
private theorem projectionUG70_20_20_7_4_4 : pluckerChunk 70 20 20 7 90 4 10 cML_projectionUG70_20_20_7_4 rIL_projectionUG70_20_20_7_4 112 6 0 217535 4515039 = (217535, 4515039) := by decide +kernel
theorem projectionUG70_20_20_7_4 : pluckerUGFast 70 20 20 7 90 4 = (217535, 4515039) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG70_20_20_7_4 root_projectionUG70_20_20_7_4 cm_projectionUG70_20_20_7_4 rl_projectionUG70_20_20_7_4
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, projectionUG70_20_20_7_4_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, projectionUG70_20_20_7_4_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, projectionUG70_20_20_7_4_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, projectionUG70_20_20_7_4_3]
  exact projectionUG70_20_20_7_4_4
private def cML_projectionUG70_20_20_7_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_projectionUG70_20_20_7_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106]
private theorem cMF_projectionUG70_20_20_7_6 : cFastB 20 20 7 90 20 20 = 112 := by decide +kernel
private theorem root_projectionUG70_20_20_7_6 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_projectionUG70_20_20_7_6 : buildCMid 20 20 7 90 (nmin (70 + 1) 20) 0 = cML_projectionUG70_20_20_7_6 := by decide +kernel
private theorem rl_projectionUG70_20_20_7_6 : buildRInf 6 112 200 1 = rIL_projectionUG70_20_20_7_6 := by decide +kernel
private theorem projectionUG70_20_20_7_6_0 : pluckerChunk 70 20 20 7 90 6 10 cML_projectionUG70_20_20_7_6 rIL_projectionUG70_20_20_7_6 112 26 84 0 0 = (78300, 768150) := by decide +kernel
private theorem projectionUG70_20_20_7_6_1 : pluckerChunk 70 20 20 7 90 6 10 cML_projectionUG70_20_20_7_6 rIL_projectionUG70_20_20_7_6 112 26 58 78300 768150 = (175852, 3302864) := by decide +kernel
private theorem projectionUG70_20_20_7_6_2 : pluckerChunk 70 20 20 7 90 6 10 cML_projectionUG70_20_20_7_6 rIL_projectionUG70_20_20_7_6 112 26 32 175852 3302864 = (199967, 4464415) := by decide +kernel
private theorem projectionUG70_20_20_7_6_3 : pluckerChunk 70 20 20 7 90 6 10 cML_projectionUG70_20_20_7_6 rIL_projectionUG70_20_20_7_6 112 26 6 199967 4464415 = (199967, 4464415) := by decide +kernel
private theorem projectionUG70_20_20_7_6_4 : pluckerChunk 70 20 20 7 90 6 10 cML_projectionUG70_20_20_7_6 rIL_projectionUG70_20_20_7_6 112 6 0 199967 4464415 = (199967, 4464415) := by decide +kernel
theorem projectionUG70_20_20_7_6 : pluckerUGFast 70 20 20 7 90 6 = (199967, 4464415) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG70_20_20_7_6 root_projectionUG70_20_20_7_6 cm_projectionUG70_20_20_7_6 rl_projectionUG70_20_20_7_6
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, projectionUG70_20_20_7_6_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, projectionUG70_20_20_7_6_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, projectionUG70_20_20_7_6_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, projectionUG70_20_20_7_6_3]
  exact projectionUG70_20_20_7_6_4

end Koala7000.MiddleBanks
