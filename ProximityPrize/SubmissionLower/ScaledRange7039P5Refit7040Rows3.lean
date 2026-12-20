import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows2
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP5_15 : Device := ⟨⟨79,108,32,32,13,11,139⟩, 25000, 10⟩
private theorem refitP5_15_stats : triStatsFast 108 32 32 13 = (26040, 1607550, 529725) := by decide +kernel
private theorem refitP5_15_rank_0 : triRankChunk 79 32 32 13 70 39 0 = 263231 := by decide +kernel
private theorem refitP5_15_rank_1 : triRankChunk 79 32 32 13 39 0 263231 = 605041 := by decide +kernel
private theorem refitP5_15_rank : triRankFastB 79 108 32 32 13 = 605041 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, refitP5_15_rank_0]
  exact refitP5_15_rank_1
private def cML_refitP5_15_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_refitP5_15_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264]
private theorem cMF_refitP5_15_v : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_refitP5_15_v : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_refitP5_15_v : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_refitP5_15_v := by decide +kernel
private theorem rl_refitP5_15_v : buildRInf 11 280 200 1 = rIL_refitP5_15_v := by decide +kernel
private theorem refitP5_15_v_0 : pluckerChunk 108 32 32 13 140 11 16 cML_refitP5_15_v rIL_refitP5_15_v 280 26 146 0 0 = (148470, 2055780) := by decide +kernel
private theorem refitP5_15_v_1 : pluckerChunk 108 32 32 13 140 11 16 cML_refitP5_15_v rIL_refitP5_15_v 280 26 120 148470 2055780 = (640752, 13088022) := by decide +kernel
private theorem refitP5_15_v_2 : pluckerChunk 108 32 32 13 140 11 16 cML_refitP5_15_v rIL_refitP5_15_v 280 26 94 640752 13088022 = (970042, 28498742) := by decide +kernel
private theorem refitP5_15_v_3 : pluckerChunk 108 32 32 13 140 11 16 cML_refitP5_15_v rIL_refitP5_15_v 280 26 68 970042 28498742 = (1110202, 38519985) := by decide +kernel
private theorem refitP5_15_v_4 : pluckerChunk 108 32 32 13 140 11 16 cML_refitP5_15_v rIL_refitP5_15_v 280 26 42 1110202 38519985 = (1118867, 39323374) := by decide +kernel
private theorem refitP5_15_v_5 : pluckerChunk 108 32 32 13 140 11 16 cML_refitP5_15_v rIL_refitP5_15_v 280 26 16 1118867 39323374 = (1118867, 39323374) := by decide +kernel
private theorem refitP5_15_v_6 : pluckerChunk 108 32 32 13 140 11 16 cML_refitP5_15_v rIL_refitP5_15_v 280 16 0 1118867 39323374 = (1118867, 39323374) := by decide +kernel
private theorem refitP5_15_v : pluckerUGFast 108 32 32 13 140 11 = (1118867, 39323374) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_15_v root_refitP5_15_v cm_refitP5_15_v rl_refitP5_15_v
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, refitP5_15_v_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, refitP5_15_v_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, refitP5_15_v_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, refitP5_15_v_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, refitP5_15_v_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, refitP5_15_v_5]
  exact refitP5_15_v_6
private def cML_refitP5_15_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_refitP5_15_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276]
private theorem cMF_refitP5_15_u : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_refitP5_15_u : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_refitP5_15_u : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_refitP5_15_u := by decide +kernel
private theorem rl_refitP5_15_u : buildRInf 10 280 200 1 = rIL_refitP5_15_u := by decide +kernel
private theorem refitP5_15_u_0 : pluckerChunk 108 32 32 13 140 10 16 cML_refitP5_15_u rIL_refitP5_15_u 280 26 146 0 0 = (150199, 1929465) := by decide +kernel
private theorem refitP5_15_u_1 : pluckerChunk 108 32 32 13 140 10 16 cML_refitP5_15_u rIL_refitP5_15_u 280 26 120 150199 1929465 = (650246, 12586545) := by decide +kernel
private theorem refitP5_15_u_2 : pluckerChunk 108 32 32 13 140 10 16 cML_refitP5_15_u rIL_refitP5_15_u 280 26 94 650246 12586545 = (988090, 28003817) := by decide +kernel
private theorem refitP5_15_u_3 : pluckerChunk 108 32 32 13 140 10 16 cML_refitP5_15_u rIL_refitP5_15_u 280 26 68 988090 28003817 = (1136735, 38470831) := by decide +kernel
private theorem refitP5_15_u_4 : pluckerChunk 108 32 32 13 140 10 16 cML_refitP5_15_u rIL_refitP5_15_u 280 26 42 1136735 38470831 = (1147924, 39495727) := by decide +kernel
private theorem refitP5_15_u_5 : pluckerChunk 108 32 32 13 140 10 16 cML_refitP5_15_u rIL_refitP5_15_u 280 26 16 1147924 39495727 = (1147924, 39495727) := by decide +kernel
private theorem refitP5_15_u_6 : pluckerChunk 108 32 32 13 140 10 16 cML_refitP5_15_u rIL_refitP5_15_u 280 16 0 1147924 39495727 = (1147924, 39495727) := by decide +kernel
private theorem refitP5_15_u : pluckerUGFast 108 32 32 13 140 10 = (1147924, 39495727) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_15_u root_refitP5_15_u cm_refitP5_15_u rl_refitP5_15_u
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, refitP5_15_u_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, refitP5_15_u_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, refitP5_15_u_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, refitP5_15_u_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, refitP5_15_u_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, refitP5_15_u_5]
  exact refitP5_15_u_6
theorem refitP5_15_checked2601_2900 : proved 2601 2900 refitP5_15 := by
  change skewCheck 2601 2900 25000 10 ⟨79,108,32,32,13,11,139⟩ = true
  exact skewCheck_of_vals refitP5_15_stats refitP5_15_rank refitP5_15_u refitP5_15_v (by decide +kernel)

def refitP5_16 : Device := ⟨⟨70,95,29,29,12,6,103⟩, 25000, 9⟩
private theorem refitP5_16_stats : triStatsFast 95 29 29 12 = (19071, 1039350, 351715) := by decide +kernel
private theorem refitP5_16_rank_0 : triRankChunk 70 29 29 12 70 26 0 = 254550 := by decide +kernel
private theorem refitP5_16_rank_1 : triRankChunk 70 29 29 12 26 0 254550 = 394995 := by decide +kernel
private theorem refitP5_16_rank : triRankFastB 70 95 29 29 12 = 394995 := by
  apply triRankFastB_of_chunk
  rw [show 95 + 1 = 70 + 26 by decide, triRankChunk_add, Nat.zero_add, refitP5_16_rank_0]
  exact refitP5_16_rank_1
private def cML_refitP5_16_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_refitP5_16_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226]
private theorem cMF_refitP5_16_v : cFastB 29 29 12 124 29 29 = 234 := by decide +kernel
private theorem root_refitP5_16_v : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_refitP5_16_v : buildCMid 29 29 12 124 (nmin (95 + 1) 29) 0 = cML_refitP5_16_v := by decide +kernel
private theorem rl_refitP5_16_v : buildRInf 6 234 200 1 = rIL_refitP5_16_v := by decide +kernel
private theorem refitP5_16_v_0 : pluckerChunk 95 29 29 12 124 6 15 cML_refitP5_16_v rIL_refitP5_16_v 234 26 127 0 0 = (134638, 1191518) := by decide +kernel
private theorem refitP5_16_v_1 : pluckerChunk 95 29 29 12 124 6 15 cML_refitP5_16_v rIL_refitP5_16_v 234 26 101 134638 1191518 = (510893, 8091854) := by decide +kernel
private theorem refitP5_16_v_2 : pluckerChunk 95 29 29 12 124 6 15 cML_refitP5_16_v rIL_refitP5_16_v 234 26 75 510893 8091854 = (737639, 17814983) := by decide +kernel
private theorem refitP5_16_v_3 : pluckerChunk 95 29 29 12 124 6 15 cML_refitP5_16_v rIL_refitP5_16_v 234 26 49 737639 17814983 = (809155, 22557457) := by decide +kernel
private theorem refitP5_16_v_4 : pluckerChunk 95 29 29 12 124 6 15 cML_refitP5_16_v rIL_refitP5_16_v 234 26 23 809155 22557457 = (809894, 22622138) := by decide +kernel
private theorem refitP5_16_v_5 : pluckerChunk 95 29 29 12 124 6 15 cML_refitP5_16_v rIL_refitP5_16_v 234 23 0 809894 22622138 = (809894, 22622138) := by decide +kernel
private theorem refitP5_16_v : pluckerUGFast 95 29 29 12 124 6 = (809894, 22622138) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_16_v root_refitP5_16_v cm_refitP5_16_v rl_refitP5_16_v
  rw [show 29 + 124 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, refitP5_16_v_0]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, refitP5_16_v_1]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, refitP5_16_v_2]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, refitP5_16_v_3]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, refitP5_16_v_4]
  exact refitP5_16_v_5
private def cML_refitP5_16_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_refitP5_16_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226]
private theorem cMF_refitP5_16_u : cFastB 29 29 12 124 29 29 = 234 := by decide +kernel
private theorem root_refitP5_16_u : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_refitP5_16_u : buildCMid 29 29 12 124 (nmin (95 + 1) 29) 0 = cML_refitP5_16_u := by decide +kernel
private theorem rl_refitP5_16_u : buildRInf 9 234 200 1 = rIL_refitP5_16_u := by decide +kernel
private theorem refitP5_16_u_0 : pluckerChunk 95 29 29 12 124 9 15 cML_refitP5_16_u rIL_refitP5_16_u 234 26 127 0 0 = (129451, 1534154) := by decide +kernel
private theorem refitP5_16_u_1 : pluckerChunk 95 29 29 12 124 9 15 cML_refitP5_16_u rIL_refitP5_16_u 234 26 101 129451 1534154 = (483545, 9306820) := by decide +kernel
private theorem refitP5_16_u_2 : pluckerChunk 95 29 29 12 124 9 15 cML_refitP5_16_u rIL_refitP5_16_u 234 26 75 483545 9306820 = (686007, 18785133) := by decide +kernel
private theorem refitP5_16_u_3 : pluckerChunk 95 29 29 12 124 9 15 cML_refitP5_16_u rIL_refitP5_16_u 234 26 49 686007 18785133 = (736636, 22304046) := by decide +kernel
private theorem refitP5_16_u_4 : pluckerChunk 95 29 29 12 124 9 15 cML_refitP5_16_u rIL_refitP5_16_u 234 26 23 736636 22304046 = (736644, 22304795) := by decide +kernel
private theorem refitP5_16_u_5 : pluckerChunk 95 29 29 12 124 9 15 cML_refitP5_16_u rIL_refitP5_16_u 234 23 0 736644 22304795 = (736644, 22304795) := by decide +kernel
private theorem refitP5_16_u : pluckerUGFast 95 29 29 12 124 9 = (736644, 22304795) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_16_u root_refitP5_16_u cm_refitP5_16_u rl_refitP5_16_u
  rw [show 29 + 124 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, refitP5_16_u_0]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, refitP5_16_u_1]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, refitP5_16_u_2]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, refitP5_16_u_3]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, refitP5_16_u_4]
  exact refitP5_16_u_5
theorem refitP5_16_checked2601_2900 : proved 2601 2900 refitP5_16 := by
  change skewCheck 2601 2900 25000 9 ⟨70,95,29,29,12,6,103⟩ = true
  exact skewCheck_of_vals refitP5_16_stats refitP5_16_rank refitP5_16_u refitP5_16_v (by decide +kernel)

def refitP5_17 : Device := ⟨⟨62,85,25,25,10,3,89⟩, 25000, 8⟩
private theorem refitP5_17_stats : triStatsFast 85 25 25 10 = (12936, 627880, 204710) := by decide +kernel
private theorem refitP5_17_rank_0 : triRankChunk 62 25 25 10 70 16 0 = 196305 := by decide +kernel
private theorem refitP5_17_rank_1 : triRankChunk 62 25 25 10 16 0 196305 = 236037 := by decide +kernel
private theorem refitP5_17_rank : triRankFastB 62 85 25 25 10 = 236037 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, refitP5_17_rank_0]
  exact refitP5_17_rank_1
private def cML_refitP5_17_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_refitP5_17_v : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164]
private theorem cMF_refitP5_17_v : cFastB 25 25 10 110 25 25 = 176 := by decide +kernel
private theorem root_refitP5_17_v : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_refitP5_17_v : buildCMid 25 25 10 110 (nmin (85 + 1) 25) 0 = cML_refitP5_17_v := by decide +kernel
private theorem rl_refitP5_17_v : buildRInf 3 176 200 1 = rIL_refitP5_17_v := by decide +kernel
private theorem refitP5_17_v_0 : pluckerChunk 85 25 25 10 110 3 13 cML_refitP5_17_v rIL_refitP5_17_v 176 26 109 0 0 = (121577, 716764) := by decide +kernel
private theorem refitP5_17_v_1 : pluckerChunk 85 25 25 10 110 3 13 cML_refitP5_17_v rIL_refitP5_17_v 176 26 83 121577 716764 = (375381, 5085333) := by decide +kernel
private theorem refitP5_17_v_2 : pluckerChunk 85 25 25 10 110 3 13 cML_refitP5_17_v rIL_refitP5_17_v 176 26 57 375381 5085333 = (512167, 10798755) := by decide +kernel
private theorem refitP5_17_v_3 : pluckerChunk 85 25 25 10 110 3 13 cML_refitP5_17_v rIL_refitP5_17_v 176 26 31 512167 10798755 = (539771, 12548728) := by decide +kernel
private theorem refitP5_17_v_4 : pluckerChunk 85 25 25 10 110 3 13 cML_refitP5_17_v rIL_refitP5_17_v 176 26 5 539771 12548728 = (539771, 12548728) := by decide +kernel
private theorem refitP5_17_v_5 : pluckerChunk 85 25 25 10 110 3 13 cML_refitP5_17_v rIL_refitP5_17_v 176 5 0 539771 12548728 = (539771, 12548728) := by decide +kernel
private theorem refitP5_17_v : pluckerUGFast 85 25 25 10 110 3 = (539771, 12548728) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_17_v root_refitP5_17_v cm_refitP5_17_v rl_refitP5_17_v
  rw [show 25 + 110 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, refitP5_17_v_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, refitP5_17_v_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, refitP5_17_v_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, refitP5_17_v_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, refitP5_17_v_4]
  exact refitP5_17_v_5
private def cML_refitP5_17_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_refitP5_17_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_refitP5_17_u : cFastB 25 25 10 110 25 25 = 176 := by decide +kernel
private theorem root_refitP5_17_u : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_refitP5_17_u : buildCMid 25 25 10 110 (nmin (85 + 1) 25) 0 = cML_refitP5_17_u := by decide +kernel
private theorem rl_refitP5_17_u : buildRInf 8 176 200 1 = rIL_refitP5_17_u := by decide +kernel
private theorem refitP5_17_u_0 : pluckerChunk 85 25 25 10 110 8 13 cML_refitP5_17_u rIL_refitP5_17_u 176 26 109 0 0 = (112995, 1231617) := by decide +kernel
private theorem refitP5_17_u_1 : pluckerChunk 85 25 25 10 110 8 13 cML_refitP5_17_u rIL_refitP5_17_u 176 26 83 112995 1231617 = (335248, 6551907) := by decide +kernel
private theorem refitP5_17_u_2 : pluckerChunk 85 25 25 10 110 8 13 cML_refitP5_17_u rIL_refitP5_17_u 176 26 57 335248 6551907 = (438624, 11591377) := by decide +kernel
private theorem refitP5_17_u_3 : pluckerChunk 85 25 25 10 110 8 13 cML_refitP5_17_u rIL_refitP5_17_u 176 26 31 438624 11591377 = (448114, 12248772) := by decide +kernel
private theorem refitP5_17_u_4 : pluckerChunk 85 25 25 10 110 8 13 cML_refitP5_17_u rIL_refitP5_17_u 176 26 5 448114 12248772 = (448114, 12248772) := by decide +kernel
private theorem refitP5_17_u_5 : pluckerChunk 85 25 25 10 110 8 13 cML_refitP5_17_u rIL_refitP5_17_u 176 5 0 448114 12248772 = (448114, 12248772) := by decide +kernel
private theorem refitP5_17_u : pluckerUGFast 85 25 25 10 110 8 = (448114, 12248772) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_17_u root_refitP5_17_u cm_refitP5_17_u rl_refitP5_17_u
  rw [show 25 + 110 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, refitP5_17_u_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, refitP5_17_u_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, refitP5_17_u_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, refitP5_17_u_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, refitP5_17_u_4]
  exact refitP5_17_u_5
theorem refitP5_17_checked2601_2900 : proved 2601 2900 refitP5_17 := by
  change skewCheck 2601 2900 25000 8 ⟨62,85,25,25,10,3,89⟩ = true
  exact skewCheck_of_vals refitP5_17_stats refitP5_17_rank refitP5_17_u refitP5_17_v (by decide +kernel)

def refitP5_18 : Device := ⟨⟨54,74,22,22,9,2,94⟩, 25000, 7⟩
private theorem refitP5_18_stats : triStatsFast 74 22 22 9 = (8960, 379085, 124890) := by decide +kernel
private theorem refitP5_18_rank_0 : triRankChunk 54 22 22 9 70 5 0 = 140714 := by decide +kernel
private theorem refitP5_18_rank_1 : triRankChunk 54 22 22 9 5 0 140714 = 142499 := by decide +kernel
private theorem refitP5_18_rank : triRankFastB 54 74 22 22 9 = 142499 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, refitP5_18_rank_0]
  exact refitP5_18_rank_1
private def cML_refitP5_18_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_refitP5_18_v : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135]
private theorem cMF_refitP5_18_v : cFastB 22 22 9 96 22 22 = 140 := by decide +kernel
private theorem root_refitP5_18_v : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_refitP5_18_v : buildCMid 22 22 9 96 (nmin (74 + 1) 22) 0 = cML_refitP5_18_v := by decide +kernel
private theorem rl_refitP5_18_v : buildRInf 2 140 200 1 = rIL_refitP5_18_v := by decide +kernel
private theorem refitP5_18_v_0 : pluckerChunk 74 22 22 9 96 2 11 cML_refitP5_18_v rIL_refitP5_18_v 140 26 92 0 0 = (99750, 509638) := by decide +kernel
private theorem refitP5_18_v_1 : pluckerChunk 74 22 22 9 96 2 11 cML_refitP5_18_v rIL_refitP5_18_v 140 26 66 99750 509638 = (263034, 3448110) := by decide +kernel
private theorem refitP5_18_v_2 : pluckerChunk 74 22 22 9 96 2 11 cML_refitP5_18_v rIL_refitP5_18_v 140 26 40 263034 3448110 = (332556, 6365996) := by decide +kernel
private theorem refitP5_18_v_3 : pluckerChunk 74 22 22 9 96 2 11 cML_refitP5_18_v rIL_refitP5_18_v 140 26 14 332556 6365996 = (336798, 6627218) := by decide +kernel
private theorem refitP5_18_v_4 : pluckerChunk 74 22 22 9 96 2 11 cML_refitP5_18_v rIL_refitP5_18_v 140 14 0 336798 6627218 = (336798, 6627218) := by decide +kernel
private theorem refitP5_18_v : pluckerUGFast 74 22 22 9 96 2 = (336798, 6627218) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_18_v root_refitP5_18_v cm_refitP5_18_v rl_refitP5_18_v
  rw [show 22 + 96 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, refitP5_18_v_0]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, refitP5_18_v_1]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refitP5_18_v_2]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refitP5_18_v_3]
  exact refitP5_18_v_4
private def cML_refitP5_18_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_refitP5_18_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem cMF_refitP5_18_u : cFastB 22 22 9 96 22 22 = 140 := by decide +kernel
private theorem root_refitP5_18_u : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_refitP5_18_u : buildCMid 22 22 9 96 (nmin (74 + 1) 22) 0 = cML_refitP5_18_u := by decide +kernel
private theorem rl_refitP5_18_u : buildRInf 7 140 200 1 = rIL_refitP5_18_u := by decide +kernel
private theorem refitP5_18_u_0 : pluckerChunk 74 22 22 9 96 7 11 cML_refitP5_18_u rIL_refitP5_18_u 140 26 92 0 0 = (91297, 937266) := by decide +kernel
private theorem refitP5_18_u_1 : pluckerChunk 74 22 22 9 96 7 11 cML_refitP5_18_u rIL_refitP5_18_u 140 26 66 91297 937266 = (227610, 4373077) := by decide +kernel
private theorem refitP5_18_u_2 : pluckerChunk 74 22 22 9 96 7 11 cML_refitP5_18_u rIL_refitP5_18_u 140 26 40 227610 4373077 = (270198, 6435286) := by decide +kernel
private theorem refitP5_18_u_3 : pluckerChunk 74 22 22 9 96 7 11 cML_refitP5_18_u rIL_refitP5_18_u 140 26 14 270198 6435286 = (270338, 6445031) := by decide +kernel
private theorem refitP5_18_u_4 : pluckerChunk 74 22 22 9 96 7 11 cML_refitP5_18_u rIL_refitP5_18_u 140 14 0 270338 6445031 = (270338, 6445031) := by decide +kernel
private theorem refitP5_18_u : pluckerUGFast 74 22 22 9 96 7 = (270338, 6445031) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_18_u root_refitP5_18_u cm_refitP5_18_u rl_refitP5_18_u
  rw [show 22 + 96 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, refitP5_18_u_0]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, refitP5_18_u_1]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refitP5_18_u_2]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refitP5_18_u_3]
  exact refitP5_18_u_4
theorem refitP5_18_checked2601_2900 : proved 2601 2900 refitP5_18 := by
  change skewCheck 2601 2900 25000 7 ⟨54,74,22,22,9,2,94⟩ = true
  exact skewCheck_of_vals refitP5_18_stats refitP5_18_rank refitP5_18_u refitP5_18_v (by decide +kernel)

def refitP5_19 : Device := ⟨⟨50,68,20,20,7,1,125⟩, 8500000, 7⟩
private theorem refitP5_19_stats : triStatsFast 68 20 20 7 = (6608, 256508, 81844) := by decide +kernel
private theorem refitP5_19_rank_0 : triRankChunk 50 20 20 7 69 0 0 = 98699 := by decide +kernel
private theorem refitP5_19_rank : triRankFastB 50 68 20 20 7 = 98699 := by
  apply triRankFastB_of_chunk
  exact refitP5_19_rank_0
private def cML_refitP5_19_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refitP5_19_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_refitP5_19_v : cFastB 20 20 7 88 20 20 = 112 := by decide +kernel
private theorem root_refitP5_19_v : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refitP5_19_v : buildCMid 20 20 7 88 (nmin (68 + 1) 20) 0 = cML_refitP5_19_v := by decide +kernel
private theorem rl_refitP5_19_v : buildRInf 1 112 200 1 = rIL_refitP5_19_v := by decide +kernel
private theorem refitP5_19_v_0 : pluckerChunk 68 20 20 7 88 1 10 cML_refitP5_19_v rIL_refitP5_19_v 112 26 82 0 0 = (83391, 368893) := by decide +kernel
private theorem refitP5_19_v_1 : pluckerChunk 68 20 20 7 88 1 10 cML_refitP5_19_v rIL_refitP5_19_v 112 26 56 83391 368893 = (198394, 2457791) := by decide +kernel
private theorem refitP5_19_v_2 : pluckerChunk 68 20 20 7 88 1 10 cML_refitP5_19_v rIL_refitP5_19_v 112 26 30 198394 2457791 = (238707, 4127655) := by decide +kernel
private theorem refitP5_19_v_3 : pluckerChunk 68 20 20 7 88 1 10 cML_refitP5_19_v rIL_refitP5_19_v 112 26 4 238707 4127655 = (239383, 4168787) := by decide +kernel
private theorem refitP5_19_v_4 : pluckerChunk 68 20 20 7 88 1 10 cML_refitP5_19_v rIL_refitP5_19_v 112 4 0 239383 4168787 = (239383, 4168787) := by decide +kernel
private theorem refitP5_19_v : pluckerUGFast 68 20 20 7 88 1 = (239383, 4168787) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_19_v root_refitP5_19_v cm_refitP5_19_v rl_refitP5_19_v
  rw [show 20 + 88 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, refitP5_19_v_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, refitP5_19_v_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, refitP5_19_v_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, refitP5_19_v_3]
  exact refitP5_19_v_4
private def cML_refitP5_19_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refitP5_19_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98]
private theorem cMF_refitP5_19_u : cFastB 20 20 7 88 20 20 = 112 := by decide +kernel
private theorem root_refitP5_19_u : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refitP5_19_u : buildCMid 20 20 7 88 (nmin (68 + 1) 20) 0 = cML_refitP5_19_u := by decide +kernel
private theorem rl_refitP5_19_u : buildRInf 7 112 200 1 = rIL_refitP5_19_u := by decide +kernel
private theorem refitP5_19_u_0 : pluckerChunk 68 20 20 7 88 7 10 cML_refitP5_19_u rIL_refitP5_19_u 112 26 82 0 0 = (73784, 800254) := by decide +kernel
private theorem refitP5_19_u_1 : pluckerChunk 68 20 20 7 88 7 10 cML_refitP5_19_u rIL_refitP5_19_u 112 26 56 73784 800254 = (162054, 3185910) := by decide +kernel
private theorem refitP5_19_u_2 : pluckerChunk 68 20 20 7 88 7 10 cML_refitP5_19_u rIL_refitP5_19_u 112 26 30 162054 3185910 = (179358, 4024189) := by decide +kernel
private theorem refitP5_19_u_3 : pluckerChunk 68 20 20 7 88 7 10 cML_refitP5_19_u rIL_refitP5_19_u 112 26 4 179358 4024189 = (179358, 4024189) := by decide +kernel
private theorem refitP5_19_u_4 : pluckerChunk 68 20 20 7 88 7 10 cML_refitP5_19_u rIL_refitP5_19_u 112 4 0 179358 4024189 = (179358, 4024189) := by decide +kernel
private theorem refitP5_19_u : pluckerUGFast 68 20 20 7 88 7 = (179358, 4024189) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_19_u root_refitP5_19_u cm_refitP5_19_u rl_refitP5_19_u
  rw [show 20 + 88 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, refitP5_19_u_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, refitP5_19_u_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, refitP5_19_u_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, refitP5_19_u_3]
  exact refitP5_19_u_4
theorem refitP5_19_checked2601_2900 : proved 2601 2900 refitP5_19 := by
  change skewCheck 2601 2900 8500000 7 ⟨50,68,20,20,7,1,125⟩ = true
  exact skewCheck_of_vals refitP5_19_stats refitP5_19_rank refitP5_19_u refitP5_19_v (by decide +kernel)

def refitP5_20 : Device := ⟨⟨74,101,29,29,12,10,153⟩, 25000, 9⟩
private theorem refitP5_20_stats : triStatsFast 101 29 29 12 = (20475, 1177644, 378313) := by decide +kernel
private theorem refitP5_20_rank_0 : triRankChunk 74 29 29 12 70 32 0 = 234636 := by decide +kernel
private theorem refitP5_20_rank_1 : triRankChunk 74 29 29 12 32 0 234636 = 449292 := by decide +kernel
private theorem refitP5_20_rank : triRankFastB 74 101 29 29 12 = 449292 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, refitP5_20_rank_0]
  exact refitP5_20_rank_1
private def cML_refitP5_20_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_refitP5_20_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215]
private theorem cMF_refitP5_20_v : cFastB 29 29 12 130 29 29 = 234 := by decide +kernel
private theorem root_refitP5_20_v : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_refitP5_20_v : buildCMid 29 29 12 130 (nmin (101 + 1) 29) 0 = cML_refitP5_20_v := by decide +kernel
private theorem rl_refitP5_20_v : buildRInf 10 234 200 1 = rIL_refitP5_20_v := by decide +kernel
private theorem refitP5_20_v_0 : pluckerChunk 101 29 29 12 130 10 15 cML_refitP5_20_v rIL_refitP5_20_v 234 26 133 0 0 = (138096, 1774380) := by decide +kernel
private theorem refitP5_20_v_1 : pluckerChunk 101 29 29 12 130 10 15 cML_refitP5_20_v rIL_refitP5_20_v 234 26 107 138096 1774380 = (521384, 10643272) := by decide +kernel
private theorem refitP5_20_v_2 : pluckerChunk 101 29 29 12 130 10 15 cML_refitP5_20_v rIL_refitP5_20_v 234 26 81 521384 10643272 = (753122, 21813691) := by decide +kernel
private theorem refitP5_20_v_3 : pluckerChunk 101 29 29 12 130 10 15 cML_refitP5_20_v rIL_refitP5_20_v 234 26 55 753122 21813691 = (828460, 27227904) := by decide +kernel
private theorem refitP5_20_v_4 : pluckerChunk 101 29 29 12 130 10 15 cML_refitP5_20_v rIL_refitP5_20_v 234 26 29 828460 27227904 = (829121, 27289844) := by decide +kernel
private theorem refitP5_20_v_5 : pluckerChunk 101 29 29 12 130 10 15 cML_refitP5_20_v rIL_refitP5_20_v 234 26 3 829121 27289844 = (829121, 27289844) := by decide +kernel
private theorem refitP5_20_v_6 : pluckerChunk 101 29 29 12 130 10 15 cML_refitP5_20_v rIL_refitP5_20_v 234 3 0 829121 27289844 = (829121, 27289844) := by decide +kernel
private theorem refitP5_20_v : pluckerUGFast 101 29 29 12 130 10 = (829121, 27289844) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_20_v root_refitP5_20_v cm_refitP5_20_v rl_refitP5_20_v
  rw [show 29 + 130 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, refitP5_20_v_0]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, refitP5_20_v_1]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, refitP5_20_v_2]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, refitP5_20_v_3]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, refitP5_20_v_4]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, refitP5_20_v_5]
  exact refitP5_20_v_6
private def cML_refitP5_20_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_refitP5_20_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226]
private theorem cMF_refitP5_20_u : cFastB 29 29 12 130 29 29 = 234 := by decide +kernel
private theorem root_refitP5_20_u : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_refitP5_20_u : buildCMid 29 29 12 130 (nmin (101 + 1) 29) 0 = cML_refitP5_20_u := by decide +kernel
private theorem rl_refitP5_20_u : buildRInf 9 234 200 1 = rIL_refitP5_20_u := by decide +kernel
private theorem refitP5_20_u_0 : pluckerChunk 101 29 29 12 130 9 15 cML_refitP5_20_u rIL_refitP5_20_u 234 26 133 0 0 = (139825, 1656710) := by decide +kernel
private theorem refitP5_20_u_1 : pluckerChunk 101 29 29 12 130 9 15 cML_refitP5_20_u rIL_refitP5_20_u 234 26 107 139825 1656710 = (529955, 10245412) := by decide +kernel
private theorem refitP5_20_u_2 : pluckerChunk 101 29 29 12 130 9 15 cML_refitP5_20_u rIL_refitP5_20_u 234 26 81 529955 10245412 = (768921, 21484029) := by decide +kernel
private theorem refitP5_20_u_3 : pluckerChunk 101 29 29 12 130 9 15 cML_refitP5_20_u rIL_refitP5_20_u 234 26 55 768921 21484029 = (850998, 27301013) := by decide +kernel
private theorem refitP5_20_u_4 : pluckerChunk 101 29 29 12 130 9 15 cML_refitP5_20_u rIL_refitP5_20_u 234 26 29 850998 27301013 = (852240, 27415568) := by decide +kernel
private theorem refitP5_20_u_5 : pluckerChunk 101 29 29 12 130 9 15 cML_refitP5_20_u rIL_refitP5_20_u 234 26 3 852240 27415568 = (852240, 27415568) := by decide +kernel
private theorem refitP5_20_u_6 : pluckerChunk 101 29 29 12 130 9 15 cML_refitP5_20_u rIL_refitP5_20_u 234 3 0 852240 27415568 = (852240, 27415568) := by decide +kernel
private theorem refitP5_20_u : pluckerUGFast 101 29 29 12 130 9 = (852240, 27415568) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_20_u root_refitP5_20_u cm_refitP5_20_u rl_refitP5_20_u
  rw [show 29 + 130 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, refitP5_20_u_0]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, refitP5_20_u_1]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, refitP5_20_u_2]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, refitP5_20_u_3]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, refitP5_20_u_4]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, refitP5_20_u_5]
  exact refitP5_20_u_6
theorem refitP5_20_checked2601_2900 : proved 2601 2900 refitP5_20 := by
  change skewCheck 2601 2900 25000 9 ⟨74,101,29,29,12,10,153⟩ = true
  exact skewCheck_of_vals refitP5_20_stats refitP5_20_rank refitP5_20_u refitP5_20_v (by decide +kernel)

def refitP5_21 : Device := ⟨⟨143,195,60,60,26,54,206⟩, 419, 5⟩
private theorem refitP5_21_stats : triStatsFast 195 60 60 26 = (156870, 17571015, 6047874) := by decide +kernel
private theorem refitP5_21_rank_0 : triRankChunk 143 60 60 26 70 126 0 = 469029 := by decide +kernel
private theorem refitP5_21_rank_1 : triRankChunk 143 60 60 26 70 56 469029 = 3993504 := by decide +kernel
private theorem refitP5_21_rank_2 : triRankChunk 143 60 60 26 56 0 3993504 = 6541374 := by decide +kernel
private theorem refitP5_21_rank : triRankFastB 143 195 60 60 26 = 6541374 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 70 + 126 by decide, triRankChunk_add, Nat.zero_add, refitP5_21_rank_0]
  rw [show 126 = 70 + 56 by decide, triRankChunk_add, Nat.zero_add, refitP5_21_rank_1]
  exact refitP5_21_rank_2
private def cML_refitP5_21_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939, 942, 944]
private def rIL_refitP5_21_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_refitP5_21_v : cFastB 60 60 26 255 60 60 = 945 := by decide +kernel
private theorem root_refitP5_21_v : Nat.sqrt 945 = 30 := by decide +kernel
private theorem cm_refitP5_21_v : buildCMid 60 60 26 255 (nmin (195 + 1) 60) 0 = cML_refitP5_21_v := by decide +kernel
private theorem rl_refitP5_21_v : buildRInf 54 945 200 1 = rIL_refitP5_21_v := by decide +kernel
private theorem refitP5_21_v_0 : pluckerChunk 195 60 60 26 255 54 30 cML_refitP5_21_v rIL_refitP5_21_v 945 26 289 0 0 = (224546, 12762154) := by decide +kernel
private theorem refitP5_21_v_1 : pluckerChunk 195 60 60 26 255 54 30 cML_refitP5_21_v rIL_refitP5_21_v 945 26 263 224546 12762154 = (1504422, 88856763) := by decide +kernel
private theorem refitP5_21_v_2 : pluckerChunk 195 60 60 26 255 54 30 cML_refitP5_21_v rIL_refitP5_21_v 945 26 237 1504422 88856763 = (3838075, 246919570) := by decide +kernel
private theorem refitP5_21_v_3 : pluckerChunk 195 60 60 26 255 54 30 cML_refitP5_21_v rIL_refitP5_21_v 945 26 211 3838075 246919570 = (5647948, 413792107) := by decide +kernel
private theorem refitP5_21_v_4 : pluckerChunk 195 60 60 26 255 54 30 cML_refitP5_21_v rIL_refitP5_21_v 945 26 185 5647948 413792107 = (6819001, 552124600) := by decide +kernel
private theorem refitP5_21_v_5 : pluckerChunk 195 60 60 26 255 54 30 cML_refitP5_21_v rIL_refitP5_21_v 945 26 159 6819001 552124600 = (7354398, 629147289) := by decide +kernel
private theorem refitP5_21_v_6 : pluckerChunk 195 60 60 26 255 54 30 cML_refitP5_21_v rIL_refitP5_21_v 945 26 133 7354398 629147289 = (7419733, 640139285) := by decide +kernel
private theorem refitP5_21_v_7 : pluckerChunk 195 60 60 26 255 54 30 cML_refitP5_21_v rIL_refitP5_21_v 945 26 107 7419733 640139285 = (7419733, 640139285) := by decide +kernel
private theorem refitP5_21_v_8 : pluckerChunk 195 60 60 26 255 54 30 cML_refitP5_21_v rIL_refitP5_21_v 945 26 81 7419733 640139285 = (7419733, 640139285) := by decide +kernel
private theorem refitP5_21_v_9 : pluckerChunk 195 60 60 26 255 54 30 cML_refitP5_21_v rIL_refitP5_21_v 945 26 55 7419733 640139285 = (7419733, 640139285) := by decide +kernel
private theorem refitP5_21_v_10 : pluckerChunk 195 60 60 26 255 54 30 cML_refitP5_21_v rIL_refitP5_21_v 945 26 29 7419733 640139285 = (7419733, 640139285) := by decide +kernel
private theorem refitP5_21_v_11 : pluckerChunk 195 60 60 26 255 54 30 cML_refitP5_21_v rIL_refitP5_21_v 945 26 3 7419733 640139285 = (7419733, 640139285) := by decide +kernel
private theorem refitP5_21_v_12 : pluckerChunk 195 60 60 26 255 54 30 cML_refitP5_21_v rIL_refitP5_21_v 945 3 0 7419733 640139285 = (7419733, 640139285) := by decide +kernel
private theorem refitP5_21_v : pluckerUGFast 195 60 60 26 255 54 = (7419733, 640139285) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_21_v root_refitP5_21_v cm_refitP5_21_v rl_refitP5_21_v
  rw [show 60 + 255 = 26 + 289 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_v_0]
  rw [show 289 = 26 + 263 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_v_1]
  rw [show 263 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_v_2]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_v_3]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_v_4]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_v_5]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_v_6]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_v_7]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_v_8]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_v_9]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_v_10]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_v_11]
  exact refitP5_21_v_12
private def cML_refitP5_21_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939, 942, 944]
private def rIL_refitP5_21_u : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916]
private theorem cMF_refitP5_21_u : cFastB 60 60 26 255 60 60 = 945 := by decide +kernel
private theorem root_refitP5_21_u : Nat.sqrt 945 = 30 := by decide +kernel
private theorem cm_refitP5_21_u : buildCMid 60 60 26 255 (nmin (195 + 1) 60) 0 = cML_refitP5_21_u := by decide +kernel
private theorem rl_refitP5_21_u : buildRInf 5 945 200 1 = rIL_refitP5_21_u := by decide +kernel
private theorem refitP5_21_u_0 : pluckerChunk 195 60 60 26 255 5 30 cML_refitP5_21_u rIL_refitP5_21_u 945 26 289 0 0 = (309267, 2421390) := by decide +kernel
private theorem refitP5_21_u_1 : pluckerChunk 195 60 60 26 255 5 30 cML_refitP5_21_u rIL_refitP5_21_u 945 26 263 309267 2421390 = (2129319, 21370092) := by decide +kernel
private theorem refitP5_21_u_2 : pluckerChunk 195 60 60 26 255 5 30 cML_refitP5_21_u rIL_refitP5_21_u 945 26 237 2129319 21370092 = (5680389, 78996124) := by decide +kernel
private theorem refitP5_21_u_3 : pluckerChunk 195 60 60 26 255 5 30 cML_refitP5_21_u rIL_refitP5_21_u 945 26 211 5680389 78996124 = (8894035, 191030420) := by decide +kernel
private theorem refitP5_21_u_4 : pluckerChunk 195 60 60 26 255 5 30 cML_refitP5_21_u rIL_refitP5_21_u 945 26 185 8894035 191030420 = (11486663, 346284868) := by decide +kernel
private theorem refitP5_21_u_5 : pluckerChunk 195 60 60 26 255 5 30 cML_refitP5_21_u rIL_refitP5_21_u 945 26 159 11486663 346284868 = (13440472, 513702495) := by decide +kernel
private theorem refitP5_21_u_6 : pluckerChunk 195 60 60 26 255 5 30 cML_refitP5_21_u rIL_refitP5_21_u 945 26 133 13440472 513702495 = (14755461, 660064750) := by decide +kernel
private theorem refitP5_21_u_7 : pluckerChunk 195 60 60 26 255 5 30 cML_refitP5_21_u rIL_refitP5_21_u 945 26 107 14755461 660064750 = (15437190, 752983985) := by decide +kernel
private theorem refitP5_21_u_8 : pluckerChunk 195 60 60 26 255 5 30 cML_refitP5_21_u rIL_refitP5_21_u 945 26 81 15437190 752983985 = (15611845, 780955336) := by decide +kernel
private theorem refitP5_21_u_9 : pluckerChunk 195 60 60 26 255 5 30 cML_refitP5_21_u rIL_refitP5_21_u 945 26 55 15611845 780955336 = (15614347, 781415743) := by decide +kernel
private theorem refitP5_21_u_10 : pluckerChunk 195 60 60 26 255 5 30 cML_refitP5_21_u rIL_refitP5_21_u 945 26 29 15614347 781415743 = (15614347, 781415743) := by decide +kernel
private theorem refitP5_21_u_11 : pluckerChunk 195 60 60 26 255 5 30 cML_refitP5_21_u rIL_refitP5_21_u 945 26 3 15614347 781415743 = (15614347, 781415743) := by decide +kernel
private theorem refitP5_21_u_12 : pluckerChunk 195 60 60 26 255 5 30 cML_refitP5_21_u rIL_refitP5_21_u 945 3 0 15614347 781415743 = (15614347, 781415743) := by decide +kernel
private theorem refitP5_21_u : pluckerUGFast 195 60 60 26 255 5 = (15614347, 781415743) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_21_u root_refitP5_21_u cm_refitP5_21_u rl_refitP5_21_u
  rw [show 60 + 255 = 26 + 289 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_u_0]
  rw [show 289 = 26 + 263 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_u_1]
  rw [show 263 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_u_2]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_u_3]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_u_4]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_u_5]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_u_6]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_u_7]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_u_8]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_u_9]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_u_10]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, refitP5_21_u_11]
  exact refitP5_21_u_12
theorem refitP5_21_checked2601_2900 : proved 2601 2900 refitP5_21 := by
  change skewCheck 2601 2900 419 5 ⟨143,195,60,60,26,54,206⟩ = true
  exact skewCheck_of_vals refitP5_21_stats refitP5_21_rank refitP5_21_u refitP5_21_v (by decide +kernel)


end Koala7039.Projection.Cases
