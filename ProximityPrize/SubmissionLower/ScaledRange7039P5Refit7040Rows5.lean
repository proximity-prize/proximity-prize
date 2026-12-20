import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows4
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP5_29 : Device := ⟨⟨40,54,17,17,7,0,56⟩, 85, 0⟩
private theorem refitP5_29_stats : triStatsFast 54 17 17 7 = (4092, 127204, 43856) := by decide +kernel
private theorem refitP5_29_rank_0 : triRankChunk 40 17 17 7 55 0 0 = 48984 := by decide +kernel
private theorem refitP5_29_rank : triRankFastB 40 54 17 17 7 = 48984 := by
  apply triRankFastB_of_chunk
  exact refitP5_29_rank_0
private def cML_refitP5_29_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_refitP5_29_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_refitP5_29_v : cFastB 17 17 7 71 17 17 = 88 := by decide +kernel
private theorem root_refitP5_29_v : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_refitP5_29_v : buildCMid 17 17 7 71 (nmin (54 + 1) 17) 0 = cML_refitP5_29_v := by decide +kernel
private theorem rl_refitP5_29_v : buildRInf 0 88 200 1 = rIL_refitP5_29_v := by decide +kernel
private theorem refitP5_29_v_0 : pluckerChunk 54 17 17 7 71 0 9 cML_refitP5_29_v rIL_refitP5_29_v 88 26 62 0 0 = (57674, 209427) := by decide +kernel
private theorem refitP5_29_v_1 : pluckerChunk 54 17 17 7 71 0 9 cML_refitP5_29_v rIL_refitP5_29_v 88 26 36 57674 209427 = (118254, 1292002) := by decide +kernel
private theorem refitP5_29_v_2 : pluckerChunk 54 17 17 7 71 0 9 cML_refitP5_29_v rIL_refitP5_29_v 88 26 10 118254 1292002 = (127159, 1630804) := by decide +kernel
private theorem refitP5_29_v_3 : pluckerChunk 54 17 17 7 71 0 9 cML_refitP5_29_v rIL_refitP5_29_v 88 10 0 127159 1630804 = (127159, 1630804) := by decide +kernel
private theorem refitP5_29_v : pluckerUGFast 54 17 17 7 71 0 = (127159, 1630804) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_29_v root_refitP5_29_v cm_refitP5_29_v rl_refitP5_29_v
  rw [show 17 + 71 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, refitP5_29_v_0]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, refitP5_29_v_1]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, refitP5_29_v_2]
  exact refitP5_29_v_3
theorem refitP5_29_checked2601_2900 : proved 2601 2900 refitP5_29 := by
  change skewCheck 2601 2900 85 0 ⟨40,54,17,17,7,0,56⟩ = true
  exact skewCheck_of_vals refitP5_29_stats refitP5_29_rank refitP5_29_v refitP5_29_v (by decide +kernel)

def refitP5_30 : Device := ⟨⟨38,52,15,15,6,1,144⟩, 79, 0⟩
private theorem refitP5_30_stats : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel
private theorem refitP5_30_rank_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
private theorem refitP5_30_rank : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact refitP5_30_rank_0
private def cML_refitP5_30_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_refitP5_30_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_refitP5_30_v : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_refitP5_30_v : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_refitP5_30_v : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_refitP5_30_v := by decide +kernel
private theorem rl_refitP5_30_v : buildRInf 1 70 200 1 = rIL_refitP5_30_v := by decide +kernel
private theorem refitP5_30_v_0 : pluckerChunk 52 15 15 6 67 1 8 cML_refitP5_30_v rIL_refitP5_30_v 70 26 56 0 0 = (46278, 253471) := by decide +kernel
private theorem refitP5_30_v_1 : pluckerChunk 52 15 15 6 67 1 8 cML_refitP5_30_v rIL_refitP5_30_v 70 26 30 46278 253471 = (84133, 1085146) := by decide +kernel
private theorem refitP5_30_v_2 : pluckerChunk 52 15 15 6 67 1 8 cML_refitP5_30_v rIL_refitP5_30_v 70 26 4 84133 1085146 = (86716, 1191345) := by decide +kernel
private theorem refitP5_30_v_3 : pluckerChunk 52 15 15 6 67 1 8 cML_refitP5_30_v rIL_refitP5_30_v 70 4 0 86716 1191345 = (86716, 1191345) := by decide +kernel
private theorem refitP5_30_v : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_30_v root_refitP5_30_v cm_refitP5_30_v rl_refitP5_30_v
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, refitP5_30_v_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, refitP5_30_v_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, refitP5_30_v_2]
  exact refitP5_30_v_3
private def cML_refitP5_30_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_refitP5_30_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_refitP5_30_u : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_refitP5_30_u : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_refitP5_30_u : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_refitP5_30_u := by decide +kernel
private theorem rl_refitP5_30_u : buildRInf 0 70 200 1 = rIL_refitP5_30_u := by decide +kernel
private theorem refitP5_30_u_0 : pluckerChunk 52 15 15 6 67 0 8 cML_refitP5_30_u rIL_refitP5_30_u 70 26 56 0 0 = (47930, 196465) := by decide +kernel
private theorem refitP5_30_u_1 : pluckerChunk 52 15 15 6 67 0 8 cML_refitP5_30_u rIL_refitP5_30_u 70 26 30 47930 196465 = (90117, 1032963) := by decide +kernel
private theorem refitP5_30_u_2 : pluckerChunk 52 15 15 6 67 0 8 cML_refitP5_30_u rIL_refitP5_30_u 70 26 4 90117 1032963 = (94281, 1196578) := by decide +kernel
private theorem refitP5_30_u_3 : pluckerChunk 52 15 15 6 67 0 8 cML_refitP5_30_u rIL_refitP5_30_u 70 4 0 94281 1196578 = (94281, 1196578) := by decide +kernel
private theorem refitP5_30_u : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_30_u root_refitP5_30_u cm_refitP5_30_u rl_refitP5_30_u
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, refitP5_30_u_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, refitP5_30_u_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, refitP5_30_u_2]
  exact refitP5_30_u_3
theorem refitP5_30_checked2601_2900 : proved 2601 2900 refitP5_30 := by
  change skewCheck 2601 2900 79 0 ⟨38,52,15,15,6,1,144⟩ = true
  exact skewCheck_of_vals refitP5_30_stats refitP5_30_rank refitP5_30_u refitP5_30_v (by decide +kernel)

def refitP5_31 : Device := ⟨⟨36,49,15,15,6,0,79⟩, 83, 0⟩
private theorem refitP5_31_stats : triStatsFast 49 15 15 6 = (2975, 83615, 28000) := by decide +kernel
private theorem refitP5_31_rank_0 : triRankChunk 36 15 15 6 50 0 0 = 31933 := by decide +kernel
private theorem refitP5_31_rank : triRankFastB 36 49 15 15 6 = 31933 := by
  apply triRankFastB_of_chunk
  exact refitP5_31_rank_0
private def cML_refitP5_31_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_refitP5_31_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_refitP5_31_v : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem root_refitP5_31_v : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_refitP5_31_v : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_refitP5_31_v := by decide +kernel
private theorem rl_refitP5_31_v : buildRInf 0 70 200 1 = rIL_refitP5_31_v := by decide +kernel
private theorem refitP5_31_v_0 : pluckerChunk 49 15 15 6 64 0 8 cML_refitP5_31_v rIL_refitP5_31_v 70 26 53 0 0 = (44507, 181936) := by decide +kernel
private theorem refitP5_31_v_1 : pluckerChunk 49 15 15 6 64 0 8 cML_refitP5_31_v rIL_refitP5_31_v 70 26 27 44507 181936 = (81238, 896705) := by decide +kernel
private theorem refitP5_31_v_2 : pluckerChunk 49 15 15 6 64 0 8 cML_refitP5_31_v rIL_refitP5_31_v 70 26 1 81238 896705 = (83574, 986505) := by decide +kernel
private theorem refitP5_31_v_3 : pluckerChunk 49 15 15 6 64 0 8 cML_refitP5_31_v rIL_refitP5_31_v 70 1 0 83574 986505 = (83574, 986505) := by decide +kernel
private theorem refitP5_31_v : pluckerUGFast 49 15 15 6 64 0 = (83574, 986505) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_31_v root_refitP5_31_v cm_refitP5_31_v rl_refitP5_31_v
  rw [show 15 + 64 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, refitP5_31_v_0]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, refitP5_31_v_1]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, refitP5_31_v_2]
  exact refitP5_31_v_3
theorem refitP5_31_checked2601_2900 : proved 2601 2900 refitP5_31 := by
  change skewCheck 2601 2900 83 0 ⟨36,49,15,15,6,0,79⟩ = true
  exact skewCheck_of_vals refitP5_31_stats refitP5_31_rank refitP5_31_v refitP5_31_v (by decide +kernel)

def refitP5_32 : Device := ⟨⟨38,52,15,15,5,0,96⟩, 85, 0⟩
private theorem refitP5_32_stats : triStatsFast 52 15 15 5 = (3003, 88913, 27585) := by decide +kernel
private theorem refitP5_32_rank_0 : triRankChunk 38 15 15 5 53 0 0 = 34116 := by decide +kernel
private theorem refitP5_32_rank : triRankFastB 38 52 15 15 5 = 34116 := by
  apply triRankFastB_of_chunk
  exact refitP5_32_rank_0
private def cML_refitP5_32_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_refitP5_32_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_refitP5_32_v : cFastB 15 15 5 67 15 15 = 66 := by decide +kernel
private theorem root_refitP5_32_v : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_refitP5_32_v : buildCMid 15 15 5 67 (nmin (52 + 1) 15) 0 = cML_refitP5_32_v := by decide +kernel
private theorem rl_refitP5_32_v : buildRInf 0 66 200 1 = rIL_refitP5_32_v := by decide +kernel
private theorem refitP5_32_v_0 : pluckerChunk 52 15 15 5 67 0 8 cML_refitP5_32_v rIL_refitP5_32_v 66 26 56 0 0 = (45707, 193583) := by decide +kernel
private theorem refitP5_32_v_1 : pluckerChunk 52 15 15 5 67 0 8 cML_refitP5_32_v rIL_refitP5_32_v 66 26 30 45707 193583 = (84931, 983916) := by decide +kernel
private theorem refitP5_32_v_2 : pluckerChunk 52 15 15 5 67 0 8 cML_refitP5_32_v rIL_refitP5_32_v 66 26 4 84931 983916 = (88615, 1129891) := by decide +kernel
private theorem refitP5_32_v_3 : pluckerChunk 52 15 15 5 67 0 8 cML_refitP5_32_v rIL_refitP5_32_v 66 4 0 88615 1129891 = (88615, 1129891) := by decide +kernel
private theorem refitP5_32_v : pluckerUGFast 52 15 15 5 67 0 = (88615, 1129891) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_32_v root_refitP5_32_v cm_refitP5_32_v rl_refitP5_32_v
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, refitP5_32_v_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, refitP5_32_v_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, refitP5_32_v_2]
  exact refitP5_32_v_3
theorem refitP5_32_checked2601_2900 : proved 2601 2900 refitP5_32 := by
  change skewCheck 2601 2900 85 0 ⟨38,52,15,15,5,0,96⟩ = true
  exact skewCheck_of_vals refitP5_32_stats refitP5_32_rank refitP5_32_v refitP5_32_v (by decide +kernel)

def refitP5_33 : Device := ⟨⟨57,78,25,25,11,4,77⟩, 85, 0⟩
private theorem refitP5_33_stats : triStatsFast 78 25 25 11 = (11970, 538890, 190936) := by decide +kernel
private theorem refitP5_33_rank_0 : triRankChunk 57 25 25 11 70 9 0 = 190139 := by decide +kernel
private theorem refitP5_33_rank_1 : triRankChunk 57 25 25 11 9 0 190139 = 198554 := by decide +kernel
private theorem refitP5_33_rank : triRankFastB 57 78 25 25 11 = 198554 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, refitP5_33_rank_0]
  exact refitP5_33_rank_1
private def cML_refitP5_33_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_refitP5_33_v : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_refitP5_33_v : cFastB 25 25 11 103 25 25 = 180 := by decide +kernel
private theorem root_refitP5_33_v : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_refitP5_33_v : buildCMid 25 25 11 103 (nmin (78 + 1) 25) 0 = cML_refitP5_33_v := by decide +kernel
private theorem rl_refitP5_33_v : buildRInf 4 180 200 1 = rIL_refitP5_33_v := by decide +kernel
private theorem refitP5_33_v_0 : pluckerChunk 78 25 25 11 103 4 13 cML_refitP5_33_v rIL_refitP5_33_v 180 26 102 0 0 = (108505, 745325) := by decide +kernel
private theorem refitP5_33_v_1 : pluckerChunk 78 25 25 11 103 4 13 cML_refitP5_33_v rIL_refitP5_33_v 180 26 76 108505 745325 = (328640, 4806296) := by decide +kernel
private theorem refitP5_33_v_2 : pluckerChunk 78 25 25 11 103 4 13 cML_refitP5_33_v rIL_refitP5_33_v 180 26 50 328640 4806296 = (428366, 9061193) := by decide +kernel
private theorem refitP5_33_v_3 : pluckerChunk 78 25 25 11 103 4 13 cML_refitP5_33_v rIL_refitP5_33_v 180 26 24 428366 9061193 = (436850, 9594512) := by decide +kernel
private theorem refitP5_33_v_4 : pluckerChunk 78 25 25 11 103 4 13 cML_refitP5_33_v rIL_refitP5_33_v 180 24 0 436850 9594512 = (436850, 9594512) := by decide +kernel
private theorem refitP5_33_v : pluckerUGFast 78 25 25 11 103 4 = (436850, 9594512) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_33_v root_refitP5_33_v cm_refitP5_33_v rl_refitP5_33_v
  rw [show 25 + 103 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, refitP5_33_v_0]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, refitP5_33_v_1]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, refitP5_33_v_2]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, refitP5_33_v_3]
  exact refitP5_33_v_4
private def cML_refitP5_33_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_refitP5_33_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169]
private theorem cMF_refitP5_33_u : cFastB 25 25 11 103 25 25 = 180 := by decide +kernel
private theorem root_refitP5_33_u : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_refitP5_33_u : buildCMid 25 25 11 103 (nmin (78 + 1) 25) 0 = cML_refitP5_33_u := by decide +kernel
private theorem rl_refitP5_33_u : buildRInf 0 180 200 1 = rIL_refitP5_33_u := by decide +kernel
private theorem refitP5_33_u_0 : pluckerChunk 78 25 25 11 103 0 13 cML_refitP5_33_u rIL_refitP5_33_u 180 26 102 0 0 = (115419, 330157) := by decide +kernel
private theorem refitP5_33_u_1 : pluckerChunk 78 25 25 11 103 0 13 cML_refitP5_33_u rIL_refitP5_33_u 180 26 76 115419 330157 = (369578, 3268555) := by decide +kernel
private theorem refitP5_33_u_2 : pluckerChunk 78 25 25 11 103 0 13 cML_refitP5_33_u rIL_refitP5_33_u 180 26 50 369578 3268555 = (509536, 8105023) := by decide +kernel
private theorem refitP5_33_u_3 : pluckerChunk 78 25 25 11 103 0 13 cML_refitP5_33_u rIL_refitP5_33_u 180 26 24 509536 8105023 = (538825, 9748424) := by decide +kernel
private theorem refitP5_33_u_4 : pluckerChunk 78 25 25 11 103 0 13 cML_refitP5_33_u rIL_refitP5_33_u 180 24 0 538825 9748424 = (538825, 9748424) := by decide +kernel
private theorem refitP5_33_u : pluckerUGFast 78 25 25 11 103 0 = (538825, 9748424) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_33_u root_refitP5_33_u cm_refitP5_33_u rl_refitP5_33_u
  rw [show 25 + 103 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, refitP5_33_u_0]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, refitP5_33_u_1]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, refitP5_33_u_2]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, refitP5_33_u_3]
  exact refitP5_33_u_4
theorem refitP5_33_checked2601_2900 : proved 2601 2900 refitP5_33 := by
  change skewCheck 2601 2900 85 0 ⟨57,78,25,25,11,4,77⟩ = true
  exact skewCheck_of_vals refitP5_33_stats refitP5_33_rank refitP5_33_u refitP5_33_v (by decide +kernel)

def refitP5_34 : Device := ⟨⟨74,101,29,29,12,13,234⟩, 25000, 9⟩
private theorem refitP5_34_stats : triStatsFast 101 29 29 12 = (20475, 1177644, 378313) := by decide +kernel
private theorem refitP5_34_rank_0 : triRankChunk 74 29 29 12 70 32 0 = 234636 := by decide +kernel
private theorem refitP5_34_rank_1 : triRankChunk 74 29 29 12 32 0 234636 = 449292 := by decide +kernel
private theorem refitP5_34_rank : triRankFastB 74 101 29 29 12 = 449292 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, refitP5_34_rank_0]
  exact refitP5_34_rank_1
private def cML_refitP5_34_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_refitP5_34_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233]
private theorem cMF_refitP5_34_v : cFastB 29 29 12 130 29 29 = 234 := by decide +kernel
private theorem root_refitP5_34_v : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_refitP5_34_v : buildCMid 29 29 12 130 (nmin (101 + 1) 29) 0 = cML_refitP5_34_v := by decide +kernel
private theorem rl_refitP5_34_v : buildRInf 13 234 200 1 = rIL_refitP5_34_v := by decide +kernel
private theorem refitP5_34_v_0 : pluckerChunk 101 29 29 12 130 13 15 cML_refitP5_34_v rIL_refitP5_34_v 234 26 133 0 0 = (132909, 2106642) := by decide +kernel
private theorem refitP5_34_v_1 : pluckerChunk 101 29 29 12 130 13 15 cML_refitP5_34_v rIL_refitP5_34_v 234 26 107 132909 2106642 = (496882, 11685468) := by decide +kernel
private theorem refitP5_34_v_2 : pluckerChunk 101 29 29 12 130 13 15 cML_refitP5_34_v rIL_refitP5_34_v 234 26 81 496882 11685468 = (708704, 22572201) := by decide +kernel
private theorem refitP5_34_v_3 : pluckerChunk 101 29 29 12 130 13 15 cML_refitP5_34_v rIL_refitP5_34_v 234 26 55 708704 22572201 = (766437, 26869130) := by decide +kernel
private theorem refitP5_34_v_4 : pluckerChunk 101 29 29 12 130 13 15 cML_refitP5_34_v rIL_refitP5_34_v 234 26 29 766437 26869130 = (766462, 26871593) := by decide +kernel
private theorem refitP5_34_v_5 : pluckerChunk 101 29 29 12 130 13 15 cML_refitP5_34_v rIL_refitP5_34_v 234 26 3 766462 26871593 = (766462, 26871593) := by decide +kernel
private theorem refitP5_34_v_6 : pluckerChunk 101 29 29 12 130 13 15 cML_refitP5_34_v rIL_refitP5_34_v 234 3 0 766462 26871593 = (766462, 26871593) := by decide +kernel
private theorem refitP5_34_v : pluckerUGFast 101 29 29 12 130 13 = (766462, 26871593) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_34_v root_refitP5_34_v cm_refitP5_34_v rl_refitP5_34_v
  rw [show 29 + 130 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, refitP5_34_v_0]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, refitP5_34_v_1]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, refitP5_34_v_2]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, refitP5_34_v_3]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, refitP5_34_v_4]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, refitP5_34_v_5]
  exact refitP5_34_v_6
private def cML_refitP5_34_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_refitP5_34_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226]
private theorem cMF_refitP5_34_u : cFastB 29 29 12 130 29 29 = 234 := by decide +kernel
private theorem root_refitP5_34_u : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_refitP5_34_u : buildCMid 29 29 12 130 (nmin (101 + 1) 29) 0 = cML_refitP5_34_u := by decide +kernel
private theorem rl_refitP5_34_u : buildRInf 9 234 200 1 = rIL_refitP5_34_u := by decide +kernel
private theorem refitP5_34_u_0 : pluckerChunk 101 29 29 12 130 9 15 cML_refitP5_34_u rIL_refitP5_34_u 234 26 133 0 0 = (139825, 1656710) := by decide +kernel
private theorem refitP5_34_u_1 : pluckerChunk 101 29 29 12 130 9 15 cML_refitP5_34_u rIL_refitP5_34_u 234 26 107 139825 1656710 = (529955, 10245412) := by decide +kernel
private theorem refitP5_34_u_2 : pluckerChunk 101 29 29 12 130 9 15 cML_refitP5_34_u rIL_refitP5_34_u 234 26 81 529955 10245412 = (768921, 21484029) := by decide +kernel
private theorem refitP5_34_u_3 : pluckerChunk 101 29 29 12 130 9 15 cML_refitP5_34_u rIL_refitP5_34_u 234 26 55 768921 21484029 = (850998, 27301013) := by decide +kernel
private theorem refitP5_34_u_4 : pluckerChunk 101 29 29 12 130 9 15 cML_refitP5_34_u rIL_refitP5_34_u 234 26 29 850998 27301013 = (852240, 27415568) := by decide +kernel
private theorem refitP5_34_u_5 : pluckerChunk 101 29 29 12 130 9 15 cML_refitP5_34_u rIL_refitP5_34_u 234 26 3 852240 27415568 = (852240, 27415568) := by decide +kernel
private theorem refitP5_34_u_6 : pluckerChunk 101 29 29 12 130 9 15 cML_refitP5_34_u rIL_refitP5_34_u 234 3 0 852240 27415568 = (852240, 27415568) := by decide +kernel
private theorem refitP5_34_u : pluckerUGFast 101 29 29 12 130 9 = (852240, 27415568) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_34_u root_refitP5_34_u cm_refitP5_34_u rl_refitP5_34_u
  rw [show 29 + 130 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, refitP5_34_u_0]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, refitP5_34_u_1]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, refitP5_34_u_2]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, refitP5_34_u_3]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, refitP5_34_u_4]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, refitP5_34_u_5]
  exact refitP5_34_u_6
theorem refitP5_34_checked2601_2900 : proved 2601 2900 refitP5_34 := by
  change skewCheck 2601 2900 25000 9 ⟨74,101,29,29,12,13,234⟩ = true
  exact skewCheck_of_vals refitP5_34_stats refitP5_34_rank refitP5_34_u refitP5_34_v (by decide +kernel)

def refitP5_35 : Device := ⟨⟨57,78,25,25,11,9,199⟩, 85, 0⟩
private theorem refitP5_35_stats : triStatsFast 78 25 25 11 = (11970, 538890, 190936) := by decide +kernel
private theorem refitP5_35_rank_0 : triRankChunk 57 25 25 11 70 9 0 = 190139 := by decide +kernel
private theorem refitP5_35_rank_1 : triRankChunk 57 25 25 11 9 0 190139 = 198554 := by decide +kernel
private theorem refitP5_35_rank : triRankFastB 57 78 25 25 11 = 198554 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, refitP5_35_rank_0]
  exact refitP5_35_rank_1
private def cML_refitP5_35_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_refitP5_35_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171]
private theorem cMF_refitP5_35_v : cFastB 25 25 11 103 25 25 = 180 := by decide +kernel
private theorem root_refitP5_35_v : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_refitP5_35_v : buildCMid 25 25 11 103 (nmin (78 + 1) 25) 0 = cML_refitP5_35_v := by decide +kernel
private theorem rl_refitP5_35_v : buildRInf 9 180 200 1 = rIL_refitP5_35_v := by decide +kernel
private theorem refitP5_35_v_0 : pluckerChunk 78 25 25 11 103 9 13 cML_refitP5_35_v rIL_refitP5_35_v 180 26 102 0 0 = (99875, 1185805) := by decide +kernel
private theorem refitP5_35_v_1 : pluckerChunk 78 25 25 11 103 9 13 cML_refitP5_35_v rIL_refitP5_35_v 180 26 76 99875 1185805 = (289684, 5882664) := by decide +kernel
private theorem refitP5_35_v_2 : pluckerChunk 78 25 25 11 103 9 13 cML_refitP5_35_v rIL_refitP5_35_v 180 26 50 289684 5882664 = (358266, 9219228) := by decide +kernel
private theorem refitP5_35_v_3 : pluckerChunk 78 25 25 11 103 9 13 cML_refitP5_35_v rIL_refitP5_35_v 180 26 24 358266 9219228 = (359446, 9301111) := by decide +kernel
private theorem refitP5_35_v_4 : pluckerChunk 78 25 25 11 103 9 13 cML_refitP5_35_v rIL_refitP5_35_v 180 24 0 359446 9301111 = (359446, 9301111) := by decide +kernel
private theorem refitP5_35_v : pluckerUGFast 78 25 25 11 103 9 = (359446, 9301111) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_35_v root_refitP5_35_v cm_refitP5_35_v rl_refitP5_35_v
  rw [show 25 + 103 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, refitP5_35_v_0]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, refitP5_35_v_1]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, refitP5_35_v_2]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, refitP5_35_v_3]
  exact refitP5_35_v_4
private def cML_refitP5_35_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_refitP5_35_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169]
private theorem cMF_refitP5_35_u : cFastB 25 25 11 103 25 25 = 180 := by decide +kernel
private theorem root_refitP5_35_u : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_refitP5_35_u : buildCMid 25 25 11 103 (nmin (78 + 1) 25) 0 = cML_refitP5_35_u := by decide +kernel
private theorem rl_refitP5_35_u : buildRInf 0 180 200 1 = rIL_refitP5_35_u := by decide +kernel
private theorem refitP5_35_u_0 : pluckerChunk 78 25 25 11 103 0 13 cML_refitP5_35_u rIL_refitP5_35_u 180 26 102 0 0 = (115419, 330157) := by decide +kernel
private theorem refitP5_35_u_1 : pluckerChunk 78 25 25 11 103 0 13 cML_refitP5_35_u rIL_refitP5_35_u 180 26 76 115419 330157 = (369578, 3268555) := by decide +kernel
private theorem refitP5_35_u_2 : pluckerChunk 78 25 25 11 103 0 13 cML_refitP5_35_u rIL_refitP5_35_u 180 26 50 369578 3268555 = (509536, 8105023) := by decide +kernel
private theorem refitP5_35_u_3 : pluckerChunk 78 25 25 11 103 0 13 cML_refitP5_35_u rIL_refitP5_35_u 180 26 24 509536 8105023 = (538825, 9748424) := by decide +kernel
private theorem refitP5_35_u_4 : pluckerChunk 78 25 25 11 103 0 13 cML_refitP5_35_u rIL_refitP5_35_u 180 24 0 538825 9748424 = (538825, 9748424) := by decide +kernel
private theorem refitP5_35_u : pluckerUGFast 78 25 25 11 103 0 = (538825, 9748424) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_35_u root_refitP5_35_u cm_refitP5_35_u rl_refitP5_35_u
  rw [show 25 + 103 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, refitP5_35_u_0]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, refitP5_35_u_1]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, refitP5_35_u_2]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, refitP5_35_u_3]
  exact refitP5_35_u_4
theorem refitP5_35_checked2601_2900 : proved 2601 2900 refitP5_35 := by
  change skewCheck 2601 2900 85 0 ⟨57,78,25,25,11,9,199⟩ = true
  exact skewCheck_of_vals refitP5_35_stats refitP5_35_rank refitP5_35_u refitP5_35_v (by decide +kernel)


end Koala7039.Projection.Cases
