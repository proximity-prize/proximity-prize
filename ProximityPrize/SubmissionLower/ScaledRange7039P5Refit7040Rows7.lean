import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows6
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP5_43 : Device := ⟨⟨36,49,14,14,5,0,95⟩, 97, 0⟩
private theorem refitP5_43_stats : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem refitP5_43_rank_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem refitP5_43_rank : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact refitP5_43_rank_0
private def cML_refitP5_43_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_refitP5_43_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_refitP5_43_v : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_refitP5_43_v : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_refitP5_43_v : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_refitP5_43_v := by decide +kernel
private theorem rl_refitP5_43_v : buildRInf 0 60 200 1 = rIL_refitP5_43_v := by decide +kernel
private theorem refitP5_43_v_0 : pluckerChunk 49 14 14 5 63 0 7 cML_refitP5_43_v rIL_refitP5_43_v 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem refitP5_43_v_1 : pluckerChunk 49 14 14 5 63 0 7 cML_refitP5_43_v rIL_refitP5_43_v 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem refitP5_43_v_2 : pluckerChunk 49 14 14 5 63 0 7 cML_refitP5_43_v rIL_refitP5_43_v 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem refitP5_43_v : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_43_v root_refitP5_43_v cm_refitP5_43_v rl_refitP5_43_v
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, refitP5_43_v_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, refitP5_43_v_1]
  exact refitP5_43_v_2
theorem refitP5_43_checked2601_2900 : proved 2601 2900 refitP5_43 := by
  change skewCheck 2601 2900 97 0 ⟨36,49,14,14,5,0,95⟩ = true
  exact skewCheck_of_vals refitP5_43_stats refitP5_43_rank refitP5_43_v refitP5_43_v (by decide +kernel)

def refitP5_44 : Device := ⟨⟨34,47,13,13,5,0,124⟩, 99, 0⟩
private theorem refitP5_44_stats : triStatsFast 47 13 13 5 = (2241, 59688, 18199) := by decide +kernel
private theorem refitP5_44_rank_0 : triRankChunk 34 13 13 5 48 0 0 = 22665 := by decide +kernel
private theorem refitP5_44_rank : triRankFastB 34 47 13 13 5 = 22665 := by
  apply triRankFastB_of_chunk
  exact refitP5_44_rank_0
private def cML_refitP5_44_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_refitP5_44_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_refitP5_44_v : cFastB 13 13 5 60 13 13 = 54 := by decide +kernel
private theorem root_refitP5_44_v : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_refitP5_44_v : buildCMid 13 13 5 60 (nmin (47 + 1) 13) 0 = cML_refitP5_44_v := by decide +kernel
private theorem rl_refitP5_44_v : buildRInf 0 54 200 1 = rIL_refitP5_44_v := by decide +kernel
private theorem refitP5_44_v_0 : pluckerChunk 47 13 13 5 60 0 7 cML_refitP5_44_v rIL_refitP5_44_v 54 26 47 0 0 = (35302, 166186) := by decide +kernel
private theorem refitP5_44_v_1 : pluckerChunk 47 13 13 5 60 0 7 cML_refitP5_44_v rIL_refitP5_44_v 54 26 21 35302 166186 = (58960, 669347) := by decide +kernel
private theorem refitP5_44_v_2 : pluckerChunk 47 13 13 5 60 0 7 cML_refitP5_44_v rIL_refitP5_44_v 54 21 0 58960 669347 = (59648, 696734) := by decide +kernel
private theorem refitP5_44_v : pluckerUGFast 47 13 13 5 60 0 = (59648, 696734) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_44_v root_refitP5_44_v cm_refitP5_44_v rl_refitP5_44_v
  rw [show 13 + 60 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, refitP5_44_v_0]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, refitP5_44_v_1]
  exact refitP5_44_v_2
theorem refitP5_44_checked2601_2900 : proved 2601 2900 refitP5_44 := by
  change skewCheck 2601 2900 99 0 ⟨34,47,13,13,5,0,124⟩ = true
  exact skewCheck_of_vals refitP5_44_stats refitP5_44_rank refitP5_44_v refitP5_44_v (by decide +kernel)

def refitP5_45 : Device := ⟨⟨49,67,21,21,9,7,216⟩, 99, 0⟩
private theorem refitP5_45_stats : triStatsFast 67 21 21 9 = (7475, 288210, 99745) := by decide +kernel
private theorem refitP5_45_rank_0 : triRankChunk 49 21 21 9 68 0 0 = 107396 := by decide +kernel
private theorem refitP5_45_rank : triRankFastB 49 67 21 21 9 = 107396 := by
  apply triRankFastB_of_chunk
  exact refitP5_45_rank_0
private def cML_refitP5_45_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_refitP5_45_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem cMF_refitP5_45_v : cFastB 21 21 9 88 21 21 = 130 := by decide +kernel
private theorem root_refitP5_45_v : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_refitP5_45_v : buildCMid 21 21 9 88 (nmin (67 + 1) 21) 0 = cML_refitP5_45_v := by decide +kernel
private theorem rl_refitP5_45_v : buildRInf 7 130 200 1 = rIL_refitP5_45_v := by decide +kernel
private theorem refitP5_45_v_0 : pluckerChunk 67 21 21 9 88 7 11 cML_refitP5_45_v rIL_refitP5_45_v 130 26 83 0 0 = (77884, 814892) := by decide +kernel
private theorem refitP5_45_v_1 : pluckerChunk 67 21 21 9 88 7 11 cML_refitP5_45_v rIL_refitP5_45_v 130 26 57 77884 814892 = (179491, 3430460) := by decide +kernel
private theorem refitP5_45_v_2 : pluckerChunk 67 21 21 9 88 7 11 cML_refitP5_45_v rIL_refitP5_45_v 130 26 31 179491 3430460 = (199158, 4357358) := by decide +kernel
private theorem refitP5_45_v_3 : pluckerChunk 67 21 21 9 88 7 11 cML_refitP5_45_v rIL_refitP5_45_v 130 26 5 199158 4357358 = (199158, 4357358) := by decide +kernel
private theorem refitP5_45_v_4 : pluckerChunk 67 21 21 9 88 7 11 cML_refitP5_45_v rIL_refitP5_45_v 130 5 0 199158 4357358 = (199158, 4357358) := by decide +kernel
private theorem refitP5_45_v : pluckerUGFast 67 21 21 9 88 7 = (199158, 4357358) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_45_v root_refitP5_45_v cm_refitP5_45_v rl_refitP5_45_v
  rw [show 21 + 88 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, refitP5_45_v_0]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, refitP5_45_v_1]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, refitP5_45_v_2]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, refitP5_45_v_3]
  exact refitP5_45_v_4
private def cML_refitP5_45_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_refitP5_45_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_refitP5_45_u : cFastB 21 21 9 88 21 21 = 130 := by decide +kernel
private theorem root_refitP5_45_u : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_refitP5_45_u : buildCMid 21 21 9 88 (nmin (67 + 1) 21) 0 = cML_refitP5_45_u := by decide +kernel
private theorem rl_refitP5_45_u : buildRInf 0 130 200 1 = rIL_refitP5_45_u := by decide +kernel
private theorem refitP5_45_u_0 : pluckerChunk 67 21 21 9 88 0 11 cML_refitP5_45_u rIL_refitP5_45_u 130 26 83 0 0 = (89740, 275684) := by decide +kernel
private theorem refitP5_45_u_1 : pluckerChunk 67 21 21 9 88 0 11 cML_refitP5_45_u rIL_refitP5_45_u 130 26 57 89740 275684 = (230790, 2333980) := by decide +kernel
private theorem refitP5_45_u_2 : pluckerChunk 67 21 21 9 88 0 11 cML_refitP5_45_u rIL_refitP5_45_u 130 26 31 230790 2333980 = (286044, 4418325) := by decide +kernel
private theorem refitP5_45_u_3 : pluckerChunk 67 21 21 9 88 0 11 cML_refitP5_45_u rIL_refitP5_45_u 130 26 5 286044 4418325 = (288154, 4538393) := by decide +kernel
private theorem refitP5_45_u_4 : pluckerChunk 67 21 21 9 88 0 11 cML_refitP5_45_u rIL_refitP5_45_u 130 5 0 288154 4538393 = (288154, 4538393) := by decide +kernel
private theorem refitP5_45_u : pluckerUGFast 67 21 21 9 88 0 = (288154, 4538393) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_45_u root_refitP5_45_u cm_refitP5_45_u rl_refitP5_45_u
  rw [show 21 + 88 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, refitP5_45_u_0]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, refitP5_45_u_1]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, refitP5_45_u_2]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, refitP5_45_u_3]
  exact refitP5_45_u_4
theorem refitP5_45_checked2601_2900 : proved 2601 2900 refitP5_45 := by
  change skewCheck 2601 2900 99 0 ⟨49,67,21,21,9,7,216⟩ = true
  exact skewCheck_of_vals refitP5_45_stats refitP5_45_rank refitP5_45_u refitP5_45_v (by decide +kernel)

def refitP5_46 : Device := ⟨⟨82,112,33,33,14,27,199⟩, 249, 1⟩
private theorem refitP5_46_stats : triStatsFast 112 33 33 14 = (28950, 1852250, 610710) := by decide +kernel
private theorem refitP5_46_rank_0 : triRankChunk 82 33 33 14 70 43 0 = 272146 := by decide +kernel
private theorem refitP5_46_rank_1 : triRankChunk 82 33 33 14 43 0 272146 = 699296 := by decide +kernel
private theorem refitP5_46_rank : triRankFastB 82 112 33 33 14 = 699296 := by
  apply triRankFastB_of_chunk
  rw [show 112 + 1 = 70 + 43 by decide, triRankChunk_add, Nat.zero_add, refitP5_46_rank_0]
  exact refitP5_46_rank_1
private def cML_refitP5_46_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 209, 222, 234, 245, 255, 264, 272, 279, 285, 290, 294, 297, 299]
private def rIL_refitP5_46_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_refitP5_46_v : cFastB 33 33 14 145 33 33 = 300 := by decide +kernel
private theorem root_refitP5_46_v : Nat.sqrt 300 = 17 := by decide +kernel
private theorem cm_refitP5_46_v : buildCMid 33 33 14 145 (nmin (112 + 1) 33) 0 = cML_refitP5_46_v := by decide +kernel
private theorem rl_refitP5_46_v : buildRInf 27 300 200 1 = rIL_refitP5_46_v := by decide +kernel
private theorem refitP5_46_v_0 : pluckerChunk 112 33 33 14 145 27 17 cML_refitP5_46_v rIL_refitP5_46_v 300 26 152 0 0 = (127722, 3812724) := by decide +kernel
private theorem refitP5_46_v_1 : pluckerChunk 112 33 33 14 145 27 17 cML_refitP5_46_v rIL_refitP5_46_v 300 26 126 127722 3812724 = (559163, 20196421) := by decide +kernel
private theorem refitP5_46_v_2 : pluckerChunk 112 33 33 14 145 27 17 cML_refitP5_46_v rIL_refitP5_46_v 300 26 100 559163 20196421 = (819033, 36291981) := by decide +kernel
private theorem refitP5_46_v_3 : pluckerChunk 112 33 33 14 145 27 17 cML_refitP5_46_v rIL_refitP5_46_v 300 26 74 819033 36291981 = (884248, 41830995) := by decide +kernel
private theorem refitP5_46_v_4 : pluckerChunk 112 33 33 14 145 27 17 cML_refitP5_46_v rIL_refitP5_46_v 300 26 48 884248 41830995 = (884248, 41830995) := by decide +kernel
private theorem refitP5_46_v_5 : pluckerChunk 112 33 33 14 145 27 17 cML_refitP5_46_v rIL_refitP5_46_v 300 26 22 884248 41830995 = (884248, 41830995) := by decide +kernel
private theorem refitP5_46_v_6 : pluckerChunk 112 33 33 14 145 27 17 cML_refitP5_46_v rIL_refitP5_46_v 300 22 0 884248 41830995 = (884248, 41830995) := by decide +kernel
private theorem refitP5_46_v : pluckerUGFast 112 33 33 14 145 27 = (884248, 41830995) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_46_v root_refitP5_46_v cm_refitP5_46_v rl_refitP5_46_v
  rw [show 33 + 145 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, refitP5_46_v_0]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, refitP5_46_v_1]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, refitP5_46_v_2]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, refitP5_46_v_3]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, refitP5_46_v_4]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, refitP5_46_v_5]
  exact refitP5_46_v_6
private def cML_refitP5_46_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 209, 222, 234, 245, 255, 264, 272, 279, 285, 290, 294, 297, 299]
private def rIL_refitP5_46_u : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286]
private theorem cMF_refitP5_46_u : cFastB 33 33 14 145 33 33 = 300 := by decide +kernel
private theorem root_refitP5_46_u : Nat.sqrt 300 = 17 := by decide +kernel
private theorem cm_refitP5_46_u : buildCMid 33 33 14 145 (nmin (112 + 1) 33) 0 = cML_refitP5_46_u := by decide +kernel
private theorem rl_refitP5_46_u : buildRInf 1 300 200 1 = rIL_refitP5_46_u := by decide +kernel
private theorem refitP5_46_u_0 : pluckerChunk 112 33 33 14 145 1 17 cML_refitP5_46_u rIL_refitP5_46_u 300 26 152 0 0 = (172676, 663396) := by decide +kernel
private theorem refitP5_46_u_1 : pluckerChunk 112 33 33 14 145 1 17 cML_refitP5_46_u rIL_refitP5_46_u 300 26 126 172676 663396 = (818720, 6663111) := by decide +kernel
private theorem refitP5_46_u_2 : pluckerChunk 112 33 33 14 145 1 17 cML_refitP5_46_u rIL_refitP5_46_u 300 26 100 818720 6663111 = (1336393, 21790463) := by decide +kernel
private theorem refitP5_46_u_3 : pluckerChunk 112 33 33 14 145 1 17 cML_refitP5_46_u rIL_refitP5_46_u 300 26 74 1336393 21790463 = (1651747, 38987253) := by decide +kernel
private theorem refitP5_46_u_4 : pluckerChunk 112 33 33 14 145 1 17 cML_refitP5_46_u rIL_refitP5_46_u 300 26 48 1651747 38987253 = (1768570, 48136309) := by decide +kernel
private theorem refitP5_46_u_5 : pluckerChunk 112 33 33 14 145 1 17 cML_refitP5_46_u rIL_refitP5_46_u 300 26 22 1768570 48136309 = (1774104, 48682007) := by decide +kernel
private theorem refitP5_46_u_6 : pluckerChunk 112 33 33 14 145 1 17 cML_refitP5_46_u rIL_refitP5_46_u 300 22 0 1774104 48682007 = (1774104, 48682007) := by decide +kernel
private theorem refitP5_46_u : pluckerUGFast 112 33 33 14 145 1 = (1774104, 48682007) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_46_u root_refitP5_46_u cm_refitP5_46_u rl_refitP5_46_u
  rw [show 33 + 145 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, refitP5_46_u_0]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, refitP5_46_u_1]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, refitP5_46_u_2]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, refitP5_46_u_3]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, refitP5_46_u_4]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, refitP5_46_u_5]
  exact refitP5_46_u_6
theorem refitP5_46_checked2601_2900 : proved 2601 2900 refitP5_46 := by
  change skewCheck 2601 2900 249 1 ⟨82,112,33,33,14,27,199⟩ = true
  exact skewCheck_of_vals refitP5_46_stats refitP5_46_rank refitP5_46_u refitP5_46_v (by decide +kernel)

def refitP5_47 : Device := ⟨⟨151,206,63,63,26,89,479⟩, 499, 3⟩
private theorem refitP5_47_stats : triStatsFast 206 63 63 26 = (180063, 21289671, 7252245) := by decide +kernel
private theorem refitP5_47_rank_0 : triRankChunk 151 63 63 26 70 137 0 = 472174 := by decide +kernel
private theorem refitP5_47_rank_1 : triRankChunk 151 63 63 26 70 67 472174 = 4114218 := by decide +kernel
private theorem refitP5_47_rank_2 : triRankChunk 151 63 63 26 67 0 4114218 = 7931280 := by decide +kernel
private theorem refitP5_47_rank : triRankFastB 151 206 63 63 26 = 7931280 := by
  apply triRankFastB_of_chunk
  rw [show 206 + 1 = 70 + 137 by decide, triRankChunk_add, Nat.zero_add, refitP5_47_rank_0]
  rw [show 137 = 70 + 67 by decide, triRankChunk_add, Nat.zero_add, refitP5_47_rank_1]
  exact refitP5_47_rank_2
private def cML_refitP5_47_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 675, 701, 726, 750, 773, 795, 816, 836, 855, 873, 890, 906, 921, 935, 948, 960, 971, 981, 990, 998, 1005, 1011, 1016, 1020, 1023, 1025]
private def rIL_refitP5_47_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem cMF_refitP5_47_v : cFastB 63 63 26 269 63 63 = 1026 := by decide +kernel
private theorem root_refitP5_47_v : Nat.sqrt 1026 = 32 := by decide +kernel
private theorem cm_refitP5_47_v : buildCMid 63 63 26 269 (nmin (206 + 1) 63) 0 = cML_refitP5_47_v := by decide +kernel
private theorem rl_refitP5_47_v : buildRInf 89 1026 200 1 = rIL_refitP5_47_v := by decide +kernel
private theorem refitP5_47_v_0 : pluckerChunk 206 63 63 26 269 89 32 cML_refitP5_47_v rIL_refitP5_47_v 1026 26 306 0 0 = (183050, 16811360) := by decide +kernel
private theorem refitP5_47_v_1 : pluckerChunk 206 63 63 26 269 89 32 cML_refitP5_47_v rIL_refitP5_47_v 1026 26 280 183050 16811360 = (1198350, 112750053) := by decide +kernel
private theorem refitP5_47_v_2 : pluckerChunk 206 63 63 26 269 89 32 cML_refitP5_47_v rIL_refitP5_47_v 1026 26 254 1198350 112750053 = (3073978, 302997191) := by decide +kernel
private theorem refitP5_47_v_3 : pluckerChunk 206 63 63 26 269 89 32 cML_refitP5_47_v rIL_refitP5_47_v 1026 26 228 3073978 302997191 = (4425094, 471580502) := by decide +kernel
private theorem refitP5_47_v_4 : pluckerChunk 206 63 63 26 269 89 32 cML_refitP5_47_v rIL_refitP5_47_v 1026 26 202 4425094 471580502 = (5084419, 570924432) := by decide +kernel
private theorem refitP5_47_v_5 : pluckerChunk 206 63 63 26 269 89 32 cML_refitP5_47_v rIL_refitP5_47_v 1026 26 176 5084419 570924432 = (5191129, 589657244) := by decide +kernel
private theorem refitP5_47_v_6 : pluckerChunk 206 63 63 26 269 89 32 cML_refitP5_47_v rIL_refitP5_47_v 1026 26 150 5191129 589657244 = (5191129, 589657244) := by decide +kernel
private theorem refitP5_47_v_7 : pluckerChunk 206 63 63 26 269 89 32 cML_refitP5_47_v rIL_refitP5_47_v 1026 26 124 5191129 589657244 = (5191129, 589657244) := by decide +kernel
private theorem refitP5_47_v_8 : pluckerChunk 206 63 63 26 269 89 32 cML_refitP5_47_v rIL_refitP5_47_v 1026 26 98 5191129 589657244 = (5191129, 589657244) := by decide +kernel
private theorem refitP5_47_v_9 : pluckerChunk 206 63 63 26 269 89 32 cML_refitP5_47_v rIL_refitP5_47_v 1026 26 72 5191129 589657244 = (5191129, 589657244) := by decide +kernel
private theorem refitP5_47_v_10 : pluckerChunk 206 63 63 26 269 89 32 cML_refitP5_47_v rIL_refitP5_47_v 1026 26 46 5191129 589657244 = (5191129, 589657244) := by decide +kernel
private theorem refitP5_47_v_11 : pluckerChunk 206 63 63 26 269 89 32 cML_refitP5_47_v rIL_refitP5_47_v 1026 26 20 5191129 589657244 = (5191129, 589657244) := by decide +kernel
private theorem refitP5_47_v_12 : pluckerChunk 206 63 63 26 269 89 32 cML_refitP5_47_v rIL_refitP5_47_v 1026 20 0 5191129 589657244 = (5191129, 589657244) := by decide +kernel
private theorem refitP5_47_v : pluckerUGFast 206 63 63 26 269 89 = (5191129, 589657244) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_47_v root_refitP5_47_v cm_refitP5_47_v rl_refitP5_47_v
  rw [show 63 + 269 = 26 + 306 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_v_0]
  rw [show 306 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_v_1]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_v_2]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_v_3]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_v_4]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_v_5]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_v_6]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_v_7]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_v_8]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_v_9]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_v_10]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_v_11]
  exact refitP5_47_v_12
private def cML_refitP5_47_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 675, 701, 726, 750, 773, 795, 816, 836, 855, 873, 890, 906, 921, 935, 948, 960, 971, 981, 990, 998, 1005, 1011, 1016, 1020, 1023, 1025]
private def rIL_refitP5_47_u : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006]
private theorem cMF_refitP5_47_u : cFastB 63 63 26 269 63 63 = 1026 := by decide +kernel
private theorem root_refitP5_47_u : Nat.sqrt 1026 = 32 := by decide +kernel
private theorem cm_refitP5_47_u : buildCMid 63 63 26 269 (nmin (206 + 1) 63) 0 = cML_refitP5_47_u := by decide +kernel
private theorem rl_refitP5_47_u : buildRInf 3 1026 200 1 = rIL_refitP5_47_u := by decide +kernel
private theorem refitP5_47_u_0 : pluckerChunk 206 63 63 26 269 3 32 cML_refitP5_47_u rIL_refitP5_47_u 1026 26 306 0 0 = (331744, 1933532) := by decide +kernel
private theorem refitP5_47_u_1 : pluckerChunk 206 63 63 26 269 3 32 cML_refitP5_47_u rIL_refitP5_47_u 1026 26 280 331744 1933532 = (2295108, 18432735) := by decide +kernel
private theorem refitP5_47_u_2 : pluckerChunk 206 63 63 26 269 3 32 cML_refitP5_47_u rIL_refitP5_47_u 1026 26 254 2295108 18432735 = (6368552, 71914622) := by decide +kernel
private theorem refitP5_47_u_3 : pluckerChunk 206 63 63 26 269 3 32 cML_refitP5_47_u rIL_refitP5_47_u 1026 26 228 6368552 71914622 = (10280811, 183954702) := by decide +kernel
private theorem refitP5_47_u_4 : pluckerChunk 206 63 63 26 269 3 32 cML_refitP5_47_u rIL_refitP5_47_u 1026 26 202 10280811 183954702 = (13554044, 354904538) := by decide +kernel
private theorem refitP5_47_u_5 : pluckerChunk 206 63 63 26 269 3 32 cML_refitP5_47_u rIL_refitP5_47_u 1026 26 176 13554044 354904538 = (16134778, 556247121) := by decide +kernel
private theorem refitP5_47_u_6 : pluckerChunk 206 63 63 26 269 3 32 cML_refitP5_47_u rIL_refitP5_47_u 1026 26 150 16134778 556247121 = (18021936, 752032308) := by decide +kernel
private theorem refitP5_47_u_7 : pluckerChunk 206 63 63 26 269 3 32 cML_refitP5_47_u rIL_refitP5_47_u 1026 26 124 18021936 752032308 = (19215557, 906199763) := by decide +kernel
private theorem refitP5_47_u_8 : pluckerChunk 206 63 63 26 269 3 32 cML_refitP5_47_u rIL_refitP5_47_u 1026 26 98 19215557 906199763 = (19749493, 988315124) := by decide +kernel
private theorem refitP5_47_u_9 : pluckerChunk 206 63 63 26 269 3 32 cML_refitP5_47_u rIL_refitP5_47_u 1026 26 72 19749493 988315124 = (19840649, 1004457133) := by decide +kernel
private theorem refitP5_47_u_10 : pluckerChunk 206 63 63 26 269 3 32 cML_refitP5_47_u rIL_refitP5_47_u 1026 26 46 19840649 1004457133 = (19840649, 1004457133) := by decide +kernel
private theorem refitP5_47_u_11 : pluckerChunk 206 63 63 26 269 3 32 cML_refitP5_47_u rIL_refitP5_47_u 1026 26 20 19840649 1004457133 = (19840649, 1004457133) := by decide +kernel
private theorem refitP5_47_u_12 : pluckerChunk 206 63 63 26 269 3 32 cML_refitP5_47_u rIL_refitP5_47_u 1026 20 0 19840649 1004457133 = (19840649, 1004457133) := by decide +kernel
private theorem refitP5_47_u : pluckerUGFast 206 63 63 26 269 3 = (19840649, 1004457133) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_47_u root_refitP5_47_u cm_refitP5_47_u rl_refitP5_47_u
  rw [show 63 + 269 = 26 + 306 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_u_0]
  rw [show 306 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_u_1]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_u_2]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_u_3]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_u_4]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_u_5]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_u_6]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_u_7]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_u_8]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_u_9]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_u_10]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, refitP5_47_u_11]
  exact refitP5_47_u_12
theorem refitP5_47_checked2601_2900 : proved 2601 2900 refitP5_47 := by
  change skewCheck 2601 2900 499 3 ⟨151,206,63,63,26,89,479⟩ = true
  exact skewCheck_of_vals refitP5_47_stats refitP5_47_rank refitP5_47_u refitP5_47_v (by decide +kernel)

def refitP5_48 : Device := ⟨⟨138,188,60,60,26,54,155⟩, 499, 3⟩
private theorem refitP5_48_stats : triStatsFast 188 60 60 26 = (150255, 16300935, 5786361) := by decide +kernel
private theorem refitP5_48_rank_0 : triRankChunk 138 60 60 26 70 119 0 = 512631 := by decide +kernel
private theorem refitP5_48_rank_1 : triRankChunk 138 60 60 26 70 49 512631 = 4137629 := by decide +kernel
private theorem refitP5_48_rank_2 : triRankChunk 138 60 60 26 49 0 4137629 = 6016773 := by decide +kernel
private theorem refitP5_48_rank : triRankFastB 138 188 60 60 26 = 6016773 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 70 + 119 by decide, triRankChunk_add, Nat.zero_add, refitP5_48_rank_0]
  rw [show 119 = 70 + 49 by decide, triRankChunk_add, Nat.zero_add, refitP5_48_rank_1]
  exact refitP5_48_rank_2
private def cML_refitP5_48_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939, 942, 944]
private def rIL_refitP5_48_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_refitP5_48_v : cFastB 60 60 26 248 60 60 = 945 := by decide +kernel
private theorem root_refitP5_48_v : Nat.sqrt 945 = 30 := by decide +kernel
private theorem cm_refitP5_48_v : buildCMid 60 60 26 248 (nmin (188 + 1) 60) 0 = cML_refitP5_48_v := by decide +kernel
private theorem rl_refitP5_48_v : buildRInf 54 945 200 1 = rIL_refitP5_48_v := by decide +kernel
private theorem refitP5_48_v_0 : pluckerChunk 188 60 60 26 248 54 30 cML_refitP5_48_v rIL_refitP5_48_v 945 26 282 0 0 = (212443, 12074537) := by decide +kernel
private theorem refitP5_48_v_1 : pluckerChunk 188 60 60 26 248 54 30 cML_refitP5_48_v rIL_refitP5_48_v 945 26 256 212443 12074537 = (1415151, 83592483) := by decide +kernel
private theorem refitP5_48_v_2 : pluckerChunk 188 60 60 26 248 54 30 cML_refitP5_48_v rIL_refitP5_48_v 945 26 230 1415151 83592483 = (3583618, 230470193) := by decide +kernel
private theorem refitP5_48_v_3 : pluckerChunk 188 60 60 26 248 54 30 cML_refitP5_48_v rIL_refitP5_48_v 945 26 204 3583618 230470193 = (5221501, 381461501) := by decide +kernel
private theorem refitP5_48_v_4 : pluckerChunk 188 60 60 26 248 54 30 cML_refitP5_48_v rIL_refitP5_48_v 945 26 178 5221501 381461501 = (6220564, 499441024) := by decide +kernel
private theorem refitP5_48_v_5 : pluckerChunk 188 60 60 26 248 54 30 cML_refitP5_48_v rIL_refitP5_48_v 945 26 152 6220564 499441024 = (6595448, 553300153) := by decide +kernel
private theorem refitP5_48_v_6 : pluckerChunk 188 60 60 26 248 54 30 cML_refitP5_48_v rIL_refitP5_48_v 945 26 126 6595448 553300153 = (6615160, 556619604) := by decide +kernel
private theorem refitP5_48_v_7 : pluckerChunk 188 60 60 26 248 54 30 cML_refitP5_48_v rIL_refitP5_48_v 945 26 100 6615160 556619604 = (6615160, 556619604) := by decide +kernel
private theorem refitP5_48_v_8 : pluckerChunk 188 60 60 26 248 54 30 cML_refitP5_48_v rIL_refitP5_48_v 945 26 74 6615160 556619604 = (6615160, 556619604) := by decide +kernel
private theorem refitP5_48_v_9 : pluckerChunk 188 60 60 26 248 54 30 cML_refitP5_48_v rIL_refitP5_48_v 945 26 48 6615160 556619604 = (6615160, 556619604) := by decide +kernel
private theorem refitP5_48_v_10 : pluckerChunk 188 60 60 26 248 54 30 cML_refitP5_48_v rIL_refitP5_48_v 945 26 22 6615160 556619604 = (6615160, 556619604) := by decide +kernel
private theorem refitP5_48_v_11 : pluckerChunk 188 60 60 26 248 54 30 cML_refitP5_48_v rIL_refitP5_48_v 945 22 0 6615160 556619604 = (6615160, 556619604) := by decide +kernel
private theorem refitP5_48_v : pluckerUGFast 188 60 60 26 248 54 = (6615160, 556619604) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_48_v root_refitP5_48_v cm_refitP5_48_v rl_refitP5_48_v
  rw [show 60 + 248 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_v_0]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_v_1]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_v_2]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_v_3]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_v_4]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_v_5]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_v_6]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_v_7]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_v_8]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_v_9]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_v_10]
  exact refitP5_48_v_11
private def cML_refitP5_48_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939, 942, 944]
private def rIL_refitP5_48_u : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943]
private theorem cMF_refitP5_48_u : cFastB 60 60 26 248 60 60 = 945 := by decide +kernel
private theorem root_refitP5_48_u : Nat.sqrt 945 = 30 := by decide +kernel
private theorem cm_refitP5_48_u : buildCMid 60 60 26 248 (nmin (188 + 1) 60) 0 = cML_refitP5_48_u := by decide +kernel
private theorem rl_refitP5_48_u : buildRInf 3 945 200 1 = rIL_refitP5_48_u := by decide +kernel
private theorem refitP5_48_u_0 : pluckerChunk 188 60 60 26 248 3 30 cML_refitP5_48_u rIL_refitP5_48_u 945 26 282 0 0 = (300622, 1752596) := by decide +kernel
private theorem refitP5_48_u_1 : pluckerChunk 188 60 60 26 248 3 30 cML_refitP5_48_u rIL_refitP5_48_u 945 26 256 300622 1752596 = (2065554, 16603269) := by decide +kernel
private theorem refitP5_48_u_2 : pluckerChunk 188 60 60 26 248 3 30 cML_refitP5_48_u rIL_refitP5_48_u 945 26 230 2065554 16603269 = (5509412, 64130299) := by decide +kernel
private theorem refitP5_48_u_3 : pluckerChunk 188 60 60 26 248 3 30 cML_refitP5_48_u rIL_refitP5_48_u 945 26 204 5509412 64130299 = (8649370, 161039856) := by decide +kernel
private theorem refitP5_48_u_4 : pluckerChunk 188 60 60 26 248 3 30 cML_refitP5_48_u rIL_refitP5_48_u 945 26 178 8649370 161039856 = (11181414, 300940884) := by decide +kernel
private theorem refitP5_48_u_5 : pluckerChunk 188 60 60 26 248 3 30 cML_refitP5_48_u rIL_refitP5_48_u 945 26 152 11181414 300940884 = (13074773, 454321670) := by decide +kernel
private theorem refitP5_48_u_6 : pluckerChunk 188 60 60 26 248 3 30 cML_refitP5_48_u rIL_refitP5_48_u 945 26 126 13074773 454321670 = (14329312, 587975424) := by decide +kernel
private theorem refitP5_48_u_7 : pluckerChunk 188 60 60 26 248 3 30 cML_refitP5_48_u rIL_refitP5_48_u 945 26 100 14329312 587975424 = (14956536, 670353014) := by decide +kernel
private theorem refitP5_48_u_8 : pluckerChunk 188 60 60 26 248 3 30 cML_refitP5_48_u rIL_refitP5_48_u 945 26 74 14956536 670353014 = (15103865, 693175853) := by decide +kernel
private theorem refitP5_48_u_9 : pluckerChunk 188 60 60 26 248 3 30 cML_refitP5_48_u rIL_refitP5_48_u 945 26 48 15103865 693175853 = (15104968, 693373618) := by decide +kernel
private theorem refitP5_48_u_10 : pluckerChunk 188 60 60 26 248 3 30 cML_refitP5_48_u rIL_refitP5_48_u 945 26 22 15104968 693373618 = (15104968, 693373618) := by decide +kernel
private theorem refitP5_48_u_11 : pluckerChunk 188 60 60 26 248 3 30 cML_refitP5_48_u rIL_refitP5_48_u 945 22 0 15104968 693373618 = (15104968, 693373618) := by decide +kernel
private theorem refitP5_48_u : pluckerUGFast 188 60 60 26 248 3 = (15104968, 693373618) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_48_u root_refitP5_48_u cm_refitP5_48_u rl_refitP5_48_u
  rw [show 60 + 248 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_u_0]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_u_1]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_u_2]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_u_3]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_u_4]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_u_5]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_u_6]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_u_7]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_u_8]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_u_9]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, refitP5_48_u_10]
  exact refitP5_48_u_11
theorem refitP5_48_checked2601_2900 : proved 2601 2900 refitP5_48 := by
  change skewCheck 2601 2900 499 3 ⟨138,188,60,60,26,54,155⟩ = true
  exact skewCheck_of_vals refitP5_48_stats refitP5_48_rank refitP5_48_u refitP5_48_v (by decide +kernel)

def refitP5_49 : Device := ⟨⟨89,122,36,36,15,30,182⟩, 374, 2⟩
private theorem refitP5_49_stats : triStatsFast 122 36 36 15 = (36960, 2576376, 849432) := by decide +kernel
private theorem refitP5_49_rank_0 : triRankChunk 89 36 36 15 70 53 0 = 287244 := by decide +kernel
private theorem refitP5_49_rank_1 : triRankChunk 89 36 36 15 53 0 287244 = 963348 := by decide +kernel
private theorem refitP5_49_rank : triRankFastB 89 122 36 36 15 = 963348 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, refitP5_49_rank_0]
  exact refitP5_49_rank_1
private def cML_refitP5_49_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_refitP5_49_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331]
private theorem cMF_refitP5_49_v : cFastB 36 36 15 158 36 36 = 352 := by decide +kernel
private theorem root_refitP5_49_v : Nat.sqrt 352 = 18 := by decide +kernel
private theorem cm_refitP5_49_v : buildCMid 36 36 15 158 (nmin (122 + 1) 36) 0 = cML_refitP5_49_v := by decide +kernel
private theorem rl_refitP5_49_v : buildRInf 30 352 200 1 = rIL_refitP5_49_v := by decide +kernel
private theorem refitP5_49_v_0 : pluckerChunk 122 36 36 15 158 30 18 cML_refitP5_49_v rIL_refitP5_49_v 352 26 168 0 0 = (139825, 4593035) := by decide +kernel
private theorem refitP5_49_v_1 : pluckerChunk 122 36 36 15 158 30 18 cML_refitP5_49_v rIL_refitP5_49_v 352 26 142 139825 4593035 = (685510, 26205494) := by decide +kernel
private theorem refitP5_49_v_2 : pluckerChunk 122 36 36 15 158 30 18 cML_refitP5_49_v rIL_refitP5_49_v 352 26 116 685510 26205494 = (1064746, 49956936) := by decide +kernel
private theorem refitP5_49_v_3 : pluckerChunk 122 36 36 15 158 30 18 cML_refitP5_49_v rIL_refitP5_49_v 352 26 90 1064746 49956936 = (1207326, 62378618) := by decide +kernel
private theorem refitP5_49_v_4 : pluckerChunk 122 36 36 15 158 30 18 cML_refitP5_49_v rIL_refitP5_49_v 352 26 64 1207326 62378618 = (1211651, 62851220) := by decide +kernel
private theorem refitP5_49_v_5 : pluckerChunk 122 36 36 15 158 30 18 cML_refitP5_49_v rIL_refitP5_49_v 352 26 38 1211651 62851220 = (1211651, 62851220) := by decide +kernel
private theorem refitP5_49_v_6 : pluckerChunk 122 36 36 15 158 30 18 cML_refitP5_49_v rIL_refitP5_49_v 352 26 12 1211651 62851220 = (1211651, 62851220) := by decide +kernel
private theorem refitP5_49_v_7 : pluckerChunk 122 36 36 15 158 30 18 cML_refitP5_49_v rIL_refitP5_49_v 352 12 0 1211651 62851220 = (1211651, 62851220) := by decide +kernel
private theorem refitP5_49_v : pluckerUGFast 122 36 36 15 158 30 = (1211651, 62851220) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_49_v root_refitP5_49_v cm_refitP5_49_v rl_refitP5_49_v
  rw [show 36 + 158 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, refitP5_49_v_0]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, refitP5_49_v_1]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, refitP5_49_v_2]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, refitP5_49_v_3]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, refitP5_49_v_4]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, refitP5_49_v_5]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, refitP5_49_v_6]
  exact refitP5_49_v_7
private def cML_refitP5_49_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_refitP5_49_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333]
private theorem cMF_refitP5_49_u : cFastB 36 36 15 158 36 36 = 352 := by decide +kernel
private theorem root_refitP5_49_u : Nat.sqrt 352 = 18 := by decide +kernel
private theorem cm_refitP5_49_u : buildCMid 36 36 15 158 (nmin (122 + 1) 36) 0 = cML_refitP5_49_u := by decide +kernel
private theorem rl_refitP5_49_u : buildRInf 2 352 200 1 = rIL_refitP5_49_u := by decide +kernel
private theorem refitP5_49_u_0 : pluckerChunk 122 36 36 15 158 2 18 cML_refitP5_49_u rIL_refitP5_49_u 352 26 168 0 0 = (188237, 910979) := by decide +kernel
private theorem refitP5_49_u_1 : pluckerChunk 122 36 36 15 158 2 18 cML_refitP5_49_u rIL_refitP5_49_u 352 26 142 188237 910979 = (983759, 8602442) := by decide +kernel
private theorem refitP5_49_u_2 : pluckerChunk 122 36 36 15 158 2 18 cML_refitP5_49_u rIL_refitP5_49_u 352 26 116 983759 8602442 = (1676955, 28363395) := by decide +kernel
private theorem refitP5_49_u_3 : pluckerChunk 122 36 36 15 158 2 18 cML_refitP5_49_u rIL_refitP5_49_u 352 26 90 1676955 28363395 = (2133489, 52969977) := by decide +kernel
private theorem refitP5_49_u_4 : pluckerChunk 122 36 36 15 158 2 18 cML_refitP5_49_u rIL_refitP5_49_u 352 26 64 2133489 52969977 = (2352570, 70191269) := by decide +kernel
private theorem refitP5_49_u_5 : pluckerChunk 122 36 36 15 158 2 18 cML_refitP5_49_u rIL_refitP5_49_u 352 26 38 2352570 70191269 = (2385240, 73458410) := by decide +kernel
private theorem refitP5_49_u_6 : pluckerChunk 122 36 36 15 158 2 18 cML_refitP5_49_u rIL_refitP5_49_u 352 26 12 2385240 73458410 = (2385240, 73458410) := by decide +kernel
private theorem refitP5_49_u_7 : pluckerChunk 122 36 36 15 158 2 18 cML_refitP5_49_u rIL_refitP5_49_u 352 12 0 2385240 73458410 = (2385240, 73458410) := by decide +kernel
private theorem refitP5_49_u : pluckerUGFast 122 36 36 15 158 2 = (2385240, 73458410) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_49_u root_refitP5_49_u cm_refitP5_49_u rl_refitP5_49_u
  rw [show 36 + 158 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, refitP5_49_u_0]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, refitP5_49_u_1]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, refitP5_49_u_2]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, refitP5_49_u_3]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, refitP5_49_u_4]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, refitP5_49_u_5]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, refitP5_49_u_6]
  exact refitP5_49_u_7
theorem refitP5_49_checked2601_2900 : proved 2601 2900 refitP5_49 := by
  change skewCheck 2601 2900 374 2 ⟨89,122,36,36,15,30,182⟩ = true
  exact skewCheck_of_vals refitP5_49_stats refitP5_49_rank refitP5_49_u refitP5_49_v (by decide +kernel)


end Koala7039.Projection.Cases
