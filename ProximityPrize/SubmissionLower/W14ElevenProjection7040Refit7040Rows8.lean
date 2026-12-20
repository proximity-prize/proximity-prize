import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows7
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refit40_50 : Device := ⟨⟨43,59,16,16,6,6,186⟩, 130, 0⟩
private theorem refit40_50_stats : triStatsFast 59 16 16 6 = (4004, 133595, 40054) := by decide +kernel
private theorem refit40_50_rank_0 : triRankChunk 43 16 16 6 60 0 0 = 51625 := by decide +kernel
private theorem refit40_50_rank : triRankFastB 43 59 16 16 6 = 51625 := by
  apply triRankFastB_of_chunk
  exact refit40_50_rank_0
private def cML_refit40_50_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_refit40_50_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69]
private theorem cMF_refit40_50_v : cFastB 16 16 6 75 16 16 = 77 := by decide +kernel
private theorem root_refit40_50_v : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_refit40_50_v : buildCMid 16 16 6 75 (nmin (59 + 1) 16) 0 = cML_refit40_50_v := by decide +kernel
private theorem rl_refit40_50_v : buildRInf 6 77 200 1 = rIL_refit40_50_v := by decide +kernel
private theorem refit40_50_v_0 : pluckerChunk 59 16 16 6 75 6 8 cML_refit40_50_v rIL_refit40_50_v 77 26 65 0 0 = (50388, 554567) := by decide +kernel
private theorem refit40_50_v_1 : pluckerChunk 59 16 16 6 75 6 8 cML_refit40_50_v rIL_refit40_50_v 77 26 39 50388 554567 = (92157, 1749748) := by decide +kernel
private theorem refit40_50_v_2 : pluckerChunk 59 16 16 6 75 6 8 cML_refit40_50_v rIL_refit40_50_v 77 26 13 92157 1749748 = (94779, 1875694) := by decide +kernel
private theorem refit40_50_v_3 : pluckerChunk 59 16 16 6 75 6 8 cML_refit40_50_v rIL_refit40_50_v 77 13 0 94779 1875694 = (94779, 1875694) := by decide +kernel
private theorem refit40_50_v : pluckerUGFast 59 16 16 6 75 6 = (94779, 1875694) := by
  apply pluckerUGFast_of_chunk cMF_refit40_50_v root_refit40_50_v cm_refit40_50_v rl_refit40_50_v
  rw [show 16 + 75 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, refit40_50_v_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, refit40_50_v_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, refit40_50_v_2]
  exact refit40_50_v_3
private def cML_refit40_50_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_refit40_50_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_refit40_50_u : cFastB 16 16 6 75 16 16 = 77 := by decide +kernel
private theorem root_refit40_50_u : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_refit40_50_u : buildCMid 16 16 6 75 (nmin (59 + 1) 16) 0 = cML_refit40_50_u := by decide +kernel
private theorem rl_refit40_50_u : buildRInf 0 77 200 1 = rIL_refit40_50_u := by decide +kernel
private theorem refit40_50_u_0 : pluckerChunk 59 16 16 6 75 0 8 cML_refit40_50_u rIL_refit40_50_u 77 26 65 0 0 = (59206, 231531) := by decide +kernel
private theorem refit40_50_u_1 : pluckerChunk 59 16 16 6 75 0 8 cML_refit40_50_u rIL_refit40_50_u 77 26 39 59206 231531 = (120689, 1425842) := by decide +kernel
private theorem refit40_50_u_2 : pluckerChunk 59 16 16 6 75 0 8 cML_refit40_50_u rIL_refit40_50_u 77 26 13 120689 1425842 = (133445, 1943848) := by decide +kernel
private theorem refit40_50_u_3 : pluckerChunk 59 16 16 6 75 0 8 cML_refit40_50_u rIL_refit40_50_u 77 13 0 133445 1943848 = (133445, 1943848) := by decide +kernel
private theorem refit40_50_u : pluckerUGFast 59 16 16 6 75 0 = (133445, 1943848) := by
  apply pluckerUGFast_of_chunk cMF_refit40_50_u root_refit40_50_u cm_refit40_50_u rl_refit40_50_u
  rw [show 16 + 75 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, refit40_50_u_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, refit40_50_u_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, refit40_50_u_2]
  exact refit40_50_u_3
theorem refit40_50_checked3101_3200 : proved 3101 3200 refit40_50 := by
  change skewCheck 3101 3200 130 0 ⟨43,59,16,16,6,6,186⟩ = true
  exact skewCheck_of_vals refit40_50_stats refit40_50_rank refit40_50_u refit40_50_v (by decide +kernel)

def refit40_51 : Device := ⟨⟨52,71,20,20,7,13,252⟩, 190, 0⟩
private theorem refit40_51_stats : triStatsFast 71 20 20 7 = (6944, 280028, 86128) := by decide +kernel
private theorem refit40_51_rank_0 : triRankChunk 52 20 20 7 70 2 0 = 107791 := by decide +kernel
private theorem refit40_51_rank_1 : triRankChunk 52 20 20 7 2 0 107791 = 107996 := by decide +kernel
private theorem refit40_51_rank : triRankFastB 52 71 20 20 7 = 107996 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, refit40_51_rank_0]
  exact refit40_51_rank_1
private def cML_refit40_51_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refit40_51_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem cMF_refit40_51_v : cFastB 20 20 7 91 20 20 = 112 := by decide +kernel
private theorem root_refit40_51_v : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refit40_51_v : buildCMid 20 20 7 91 (nmin (71 + 1) 20) 0 = cML_refit40_51_v := by decide +kernel
private theorem rl_refit40_51_v : buildRInf 13 112 200 1 = rIL_refit40_51_v := by decide +kernel
private theorem refit40_51_v_0 : pluckerChunk 71 20 20 7 91 13 10 cML_refit40_51_v rIL_refit40_51_v 112 26 85 0 0 = (69247, 1169884) := by decide +kernel
private theorem refit40_51_v_1 : pluckerChunk 71 20 20 7 91 13 10 cML_refit40_51_v rIL_refit40_51_v 112 26 59 69247 1169884 = (148261, 3779660) := by decide +kernel
private theorem refit40_51_v_2 : pluckerChunk 71 20 20 7 91 13 10 cML_refit40_51_v rIL_refit40_51_v 112 26 33 148261 3779660 = (159907, 4405945) := by decide +kernel
private theorem refit40_51_v_3 : pluckerChunk 71 20 20 7 91 13 10 cML_refit40_51_v rIL_refit40_51_v 112 26 7 159907 4405945 = (159907, 4405945) := by decide +kernel
private theorem refit40_51_v_4 : pluckerChunk 71 20 20 7 91 13 10 cML_refit40_51_v rIL_refit40_51_v 112 7 0 159907 4405945 = (159907, 4405945) := by decide +kernel
private theorem refit40_51_v : pluckerUGFast 71 20 20 7 91 13 = (159907, 4405945) := by
  apply pluckerUGFast_of_chunk cMF_refit40_51_v root_refit40_51_v cm_refit40_51_v rl_refit40_51_v
  rw [show 20 + 91 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, refit40_51_v_0]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, refit40_51_v_1]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, refit40_51_v_2]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, refit40_51_v_3]
  exact refit40_51_v_4
private def cML_refit40_51_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refit40_51_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem cMF_refit40_51_u : cFastB 20 20 7 91 20 20 = 112 := by decide +kernel
private theorem root_refit40_51_u : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refit40_51_u : buildCMid 20 20 7 91 (nmin (71 + 1) 20) 0 = cML_refit40_51_u := by decide +kernel
private theorem rl_refit40_51_u : buildRInf 0 112 200 1 = rIL_refit40_51_u := by decide +kernel
private theorem refit40_51_u_0 : pluckerChunk 71 20 20 7 91 0 10 cML_refit40_51_u rIL_refit40_51_u 112 26 85 0 0 = (89554, 294029) := by decide +kernel
private theorem refit40_51_u_1 : pluckerChunk 71 20 20 7 91 0 10 cML_refit40_51_u rIL_refit40_51_u 112 26 59 89554 294029 = (220070, 2388073) := by decide +kernel
private theorem refit40_51_u_2 : pluckerChunk 71 20 20 7 91 0 10 cML_refit40_51_u rIL_refit40_51_u 112 26 33 220070 2388073 = (275868, 4611996) := by decide +kernel
private theorem refit40_51_u_3 : pluckerChunk 71 20 20 7 91 0 10 cML_refit40_51_u rIL_refit40_51_u 112 26 7 275868 4611996 = (279270, 4813651) := by decide +kernel
private theorem refit40_51_u_4 : pluckerChunk 71 20 20 7 91 0 10 cML_refit40_51_u rIL_refit40_51_u 112 7 0 279270 4813651 = (279270, 4813651) := by decide +kernel
private theorem refit40_51_u : pluckerUGFast 71 20 20 7 91 0 = (279270, 4813651) := by
  apply pluckerUGFast_of_chunk cMF_refit40_51_u root_refit40_51_u cm_refit40_51_u rl_refit40_51_u
  rw [show 20 + 91 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, refit40_51_u_0]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, refit40_51_u_1]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, refit40_51_u_2]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, refit40_51_u_3]
  exact refit40_51_u_4
theorem refit40_51_checked3101_3200 : proved 3101 3200 refit40_51 := by
  change skewCheck 3101 3200 190 0 ⟨52,71,20,20,7,13,252⟩ = true
  exact skewCheck_of_vals refit40_51_stats refit40_51_rank refit40_51_u refit40_51_v (by decide +kernel)

def refit40_52 : Device := ⟨⟨125,171,52,52,21,73,374⟩, 559, 2⟩
private theorem refit40_52_stats : triStatsFast 171 52 52 21 = (102784, 10080048, 3404698) := by decide +kernel
private theorem refit40_52_rank_0 : triRankChunk 125 52 52 21 70 102 0 = 396275 := by decide +kernel
private theorem refit40_52_rank_1 : triRankChunk 125 52 52 21 70 32 396275 = 3155135 := by decide +kernel
private theorem refit40_52_rank_2 : triRankChunk 125 52 52 21 32 0 3155135 = 3742832 := by decide +kernel
private theorem refit40_52_rank : triRankFastB 125 171 52 52 21 = 3742832 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 70 + 102 by decide, triRankChunk_add, Nat.zero_add, refit40_52_rank_0]
  rw [show 102 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, refit40_52_rank_1]
  exact refit40_52_rank_2
private def cML_refit40_52_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_refit40_52_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675]
private theorem cMF_refit40_52_v : cFastB 52 52 21 223 52 52 = 704 := by decide +kernel
private theorem root_refit40_52_v : Nat.sqrt 704 = 26 := by decide +kernel
private theorem cm_refit40_52_v : buildCMid 52 52 21 223 (nmin (171 + 1) 52) 0 = cML_refit40_52_v := by decide +kernel
private theorem rl_refit40_52_v : buildRInf 73 704 200 1 = rIL_refit40_52_v := by decide +kernel
private theorem refit40_52_v_0 : pluckerChunk 171 52 52 21 223 73 26 cML_refit40_52_v rIL_refit40_52_v 704 26 249 0 0 = (150199, 11392002) := by decide +kernel
private theorem refit40_52_v_1 : pluckerChunk 171 52 52 21 223 73 26 cML_refit40_52_v rIL_refit40_52_v 704 26 223 150199 11392002 = (950383, 74301286) := by decide +kernel
private theorem refit40_52_v_2 : pluckerChunk 171 52 52 21 223 73 26 cML_refit40_52_v rIL_refit40_52_v 704 26 197 950383 74301286 = (1928387, 164467767) := by decide +kernel
private theorem refit40_52_v_3 : pluckerChunk 171 52 52 21 223 73 26 cML_refit40_52_v rIL_refit40_52_v 704 26 171 1928387 164467767 = (2430398, 223632762) := by decide +kernel
private theorem refit40_52_v_4 : pluckerChunk 171 52 52 21 223 73 26 cML_refit40_52_v rIL_refit40_52_v 704 26 145 2430398 223632762 = (2521862, 236603498) := by decide +kernel
private theorem refit40_52_v_5 : pluckerChunk 171 52 52 21 223 73 26 cML_refit40_52_v rIL_refit40_52_v 704 26 119 2521862 236603498 = (2521862, 236603498) := by decide +kernel
private theorem refit40_52_v_6 : pluckerChunk 171 52 52 21 223 73 26 cML_refit40_52_v rIL_refit40_52_v 704 26 93 2521862 236603498 = (2521862, 236603498) := by decide +kernel
private theorem refit40_52_v_7 : pluckerChunk 171 52 52 21 223 73 26 cML_refit40_52_v rIL_refit40_52_v 704 26 67 2521862 236603498 = (2521862, 236603498) := by decide +kernel
private theorem refit40_52_v_8 : pluckerChunk 171 52 52 21 223 73 26 cML_refit40_52_v rIL_refit40_52_v 704 26 41 2521862 236603498 = (2521862, 236603498) := by decide +kernel
private theorem refit40_52_v_9 : pluckerChunk 171 52 52 21 223 73 26 cML_refit40_52_v rIL_refit40_52_v 704 26 15 2521862 236603498 = (2521862, 236603498) := by decide +kernel
private theorem refit40_52_v_10 : pluckerChunk 171 52 52 21 223 73 26 cML_refit40_52_v rIL_refit40_52_v 704 15 0 2521862 236603498 = (2521862, 236603498) := by decide +kernel
private theorem refit40_52_v : pluckerUGFast 171 52 52 21 223 73 = (2521862, 236603498) := by
  apply pluckerUGFast_of_chunk cMF_refit40_52_v root_refit40_52_v cm_refit40_52_v rl_refit40_52_v
  rw [show 52 + 223 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, refit40_52_v_0]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, refit40_52_v_1]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, refit40_52_v_2]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, refit40_52_v_3]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, refit40_52_v_4]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, refit40_52_v_5]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refit40_52_v_6]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refit40_52_v_7]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refit40_52_v_8]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refit40_52_v_9]
  exact refit40_52_v_10
private def cML_refit40_52_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_refit40_52_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693]
private theorem cMF_refit40_52_u : cFastB 52 52 21 223 52 52 = 704 := by decide +kernel
private theorem root_refit40_52_u : Nat.sqrt 704 = 26 := by decide +kernel
private theorem cm_refit40_52_u : buildCMid 52 52 21 223 (nmin (171 + 1) 52) 0 = cML_refit40_52_u := by decide +kernel
private theorem rl_refit40_52_u : buildRInf 2 704 200 1 = rIL_refit40_52_u := by decide +kernel
private theorem refit40_52_u_0 : pluckerChunk 171 52 52 21 223 2 26 cML_refit40_52_u rIL_refit40_52_u 704 26 249 0 0 = (272958, 1318806) := by decide +kernel
private theorem refit40_52_u_1 : pluckerChunk 171 52 52 21 223 2 26 cML_refit40_52_u rIL_refit40_52_u 704 26 223 272958 1318806 = (1851186, 13113135) := by decide +kernel
private theorem refit40_52_u_2 : pluckerChunk 171 52 52 21 223 2 26 cML_refit40_52_u rIL_refit40_52_u 704 26 197 1851186 13113135 = (4231233, 51069778) := by decide +kernel
private theorem refit40_52_u_3 : pluckerChunk 171 52 52 21 223 2 26 cML_refit40_52_u rIL_refit40_52_u 704 26 171 4231233 51069778 = (6222174, 124087375) := by decide +kernel
private theorem refit40_52_u_4 : pluckerChunk 171 52 52 21 223 2 26 cML_refit40_52_u rIL_refit40_52_u 704 26 145 6222174 124087375 = (7741692, 218559051) := by decide +kernel
private theorem refit40_52_u_5 : pluckerChunk 171 52 52 21 223 2 26 cML_refit40_52_u rIL_refit40_52_u 704 26 119 7741692 218559051 = (8785306, 310190175) := by decide +kernel
private theorem refit40_52_u_6 : pluckerChunk 171 52 52 21 223 2 26 cML_refit40_52_u rIL_refit40_52_u 704 26 93 8785306 310190175 = (9354306, 374398397) := by decide +kernel
private theorem refit40_52_u_7 : pluckerChunk 171 52 52 21 223 2 26 cML_refit40_52_u rIL_refit40_52_u 704 26 67 9354306 374398397 = (9515597, 396405995) := by decide +kernel
private theorem refit40_52_u_8 : pluckerChunk 171 52 52 21 223 2 26 cML_refit40_52_u rIL_refit40_52_u 704 26 41 9515597 396405995 = (9519132, 396968099) := by decide +kernel
private theorem refit40_52_u_9 : pluckerChunk 171 52 52 21 223 2 26 cML_refit40_52_u rIL_refit40_52_u 704 26 15 9519132 396968099 = (9519132, 396968099) := by decide +kernel
private theorem refit40_52_u_10 : pluckerChunk 171 52 52 21 223 2 26 cML_refit40_52_u rIL_refit40_52_u 704 15 0 9519132 396968099 = (9519132, 396968099) := by decide +kernel
private theorem refit40_52_u : pluckerUGFast 171 52 52 21 223 2 = (9519132, 396968099) := by
  apply pluckerUGFast_of_chunk cMF_refit40_52_u root_refit40_52_u cm_refit40_52_u rl_refit40_52_u
  rw [show 52 + 223 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, refit40_52_u_0]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, refit40_52_u_1]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, refit40_52_u_2]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, refit40_52_u_3]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, refit40_52_u_4]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, refit40_52_u_5]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refit40_52_u_6]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refit40_52_u_7]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refit40_52_u_8]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refit40_52_u_9]
  exact refit40_52_u_10
theorem refit40_52_checked3101_3200 : proved 3101 3200 refit40_52 := by
  change skewCheck 3101 3200 559 2 ⟨125,171,52,52,21,73,374⟩ = true
  exact skewCheck_of_vals refit40_52_stats refit40_52_rank refit40_52_u refit40_52_v (by decide +kernel)

def refit40_53 : Device := ⟨⟨135,185,55,55,22,35,106⟩, 572, 2⟩
private theorem refit40_53_stats : triStatsFast 185 55 55 22 = (123947, 13114531, 4341480) := by decide +kernel
private theorem refit40_53_rank_0 : triRankChunk 135 55 55 22 70 116 0 = 386559 := by decide +kernel
private theorem refit40_53_rank_1 : triRankChunk 135 55 55 22 70 46 386559 = 3382425 := by decide +kernel
private theorem refit40_53_rank_2 : triRankChunk 135 55 55 22 46 0 3382425 = 4880234 := by decide +kernel
private theorem refit40_53_rank : triRankFastB 135 185 55 55 22 = 4880234 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 70 + 116 by decide, triRankChunk_add, Nat.zero_add, refit40_53_rank_0]
  rw [show 116 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, refit40_53_rank_1]
  exact refit40_53_rank_2
private def cML_refit40_53_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 551, 572, 592, 611, 629, 646, 662, 677, 691, 704, 716, 727, 737, 746, 754, 761, 767, 772, 776, 779, 781]
private def rIL_refit40_53_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768]
private theorem cMF_refit40_53_v : cFastB 55 55 22 240 55 55 = 782 := by decide +kernel
private theorem root_refit40_53_v : Nat.sqrt 782 = 27 := by decide +kernel
private theorem cm_refit40_53_v : buildCMid 55 55 22 240 (nmin (185 + 1) 55) 0 = cML_refit40_53_v := by decide +kernel
private theorem rl_refit40_53_v : buildRInf 35 782 200 1 = rIL_refit40_53_v := by decide +kernel
private theorem refit40_53_v_0 : pluckerChunk 185 55 55 22 240 35 27 cML_refit40_53_v rIL_refit40_53_v 782 26 269 0 0 = (240107, 9084200) := by decide +kernel
private theorem refit40_53_v_1 : pluckerChunk 185 55 55 22 240 35 27 cML_refit40_53_v rIL_refit40_53_v 782 26 243 240107 9084200 = (1614676, 64730029) := by decide +kernel
private theorem refit40_53_v_2 : pluckerChunk 185 55 55 22 240 35 27 cML_refit40_53_v rIL_refit40_53_v 782 26 217 1614676 64730029 = (3763272, 176645769) := by decide +kernel
private theorem refit40_53_v_3 : pluckerChunk 185 55 55 22 240 35 27 cML_refit40_53_v rIL_refit40_53_v 782 26 191 3763272 176645769 = (5400466, 303998202) := by decide +kernel
private theorem refit40_53_v_4 : pluckerChunk 185 55 55 22 240 35 27 cML_refit40_53_v rIL_refit40_53_v 782 26 165 5400466 303998202 = (6509028, 418952119) := by decide +kernel
private theorem refit40_53_v_5 : pluckerChunk 185 55 55 22 240 35 27 cML_refit40_53_v rIL_refit40_53_v 782 26 139 6509028 418952119 = (7089039, 494027236) := by decide +kernel
private theorem refit40_53_v_6 : pluckerChunk 185 55 55 22 240 35 27 cML_refit40_53_v rIL_refit40_53_v 782 26 113 7089039 494027236 = (7205792, 511988714) := by decide +kernel
private theorem refit40_53_v_7 : pluckerChunk 185 55 55 22 240 35 27 cML_refit40_53_v rIL_refit40_53_v 782 26 87 7205792 511988714 = (7205792, 511988714) := by decide +kernel
private theorem refit40_53_v_8 : pluckerChunk 185 55 55 22 240 35 27 cML_refit40_53_v rIL_refit40_53_v 782 26 61 7205792 511988714 = (7205792, 511988714) := by decide +kernel
private theorem refit40_53_v_9 : pluckerChunk 185 55 55 22 240 35 27 cML_refit40_53_v rIL_refit40_53_v 782 26 35 7205792 511988714 = (7205792, 511988714) := by decide +kernel
private theorem refit40_53_v_10 : pluckerChunk 185 55 55 22 240 35 27 cML_refit40_53_v rIL_refit40_53_v 782 26 9 7205792 511988714 = (7205792, 511988714) := by decide +kernel
private theorem refit40_53_v_11 : pluckerChunk 185 55 55 22 240 35 27 cML_refit40_53_v rIL_refit40_53_v 782 9 0 7205792 511988714 = (7205792, 511988714) := by decide +kernel
private theorem refit40_53_v : pluckerUGFast 185 55 55 22 240 35 = (7205792, 511988714) := by
  apply pluckerUGFast_of_chunk cMF_refit40_53_v root_refit40_53_v cm_refit40_53_v rl_refit40_53_v
  rw [show 55 + 240 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_v_0]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_v_1]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_v_2]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_v_3]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_v_4]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_v_5]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_v_6]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_v_7]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_v_8]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_v_9]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_v_10]
  exact refit40_53_v_11
private def cML_refit40_53_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 551, 572, 592, 611, 629, 646, 662, 677, 691, 704, 716, 727, 737, 746, 754, 761, 767, 772, 776, 779, 781]
private def rIL_refit40_53_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775]
private theorem cMF_refit40_53_u : cFastB 55 55 22 240 55 55 = 782 := by decide +kernel
private theorem root_refit40_53_u : Nat.sqrt 782 = 27 := by decide +kernel
private theorem cm_refit40_53_u : buildCMid 55 55 22 240 (nmin (185 + 1) 55) 0 = cML_refit40_53_u := by decide +kernel
private theorem rl_refit40_53_u : buildRInf 2 782 200 1 = rIL_refit40_53_u := by decide +kernel
private theorem refit40_53_u_0 : pluckerChunk 185 55 55 22 240 2 27 cML_refit40_53_u rIL_refit40_53_u 782 26 269 0 0 = (297164, 1435328) := by decide +kernel
private theorem refit40_53_u_1 : pluckerChunk 185 55 55 22 240 2 27 cML_refit40_53_u rIL_refit40_53_u 782 26 243 297164 1435328 = (2034568, 14358747) := by decide +kernel
private theorem refit40_53_u_2 : pluckerChunk 185 55 55 22 240 2 27 cML_refit40_53_u rIL_refit40_53_u 782 26 217 2034568 14358747 = (4944667, 56726040) := by decide +kernel
private theorem refit40_53_u_3 : pluckerChunk 185 55 55 22 240 2 27 cML_refit40_53_u rIL_refit40_53_u 782 26 191 4944667 56726040 = (7472326, 142031120) := by decide +kernel
private theorem refit40_53_u_4 : pluckerChunk 185 55 55 22 240 2 27 cML_refit40_53_u rIL_refit40_53_u 782 26 165 7472326 142031120 = (9483010, 260488953) := by decide +kernel
private theorem refit40_53_u_5 : pluckerChunk 185 55 55 22 240 2 27 cML_refit40_53_u rIL_refit40_53_u 782 26 139 9483010 260488953 = (10965062, 385969750) := by decide +kernel
private theorem refit40_53_u_6 : pluckerChunk 185 55 55 22 240 2 27 cML_refit40_53_u rIL_refit40_53_u 782 26 113 10965062 385969750 = (11918482, 490984647) := by decide +kernel
private theorem refit40_53_u_7 : pluckerChunk 185 55 55 22 240 2 27 cML_refit40_53_u rIL_refit40_53_u 782 26 87 11918482 490984647 = (12357058, 550088290) := by decide +kernel
private theorem refit40_53_u_8 : pluckerChunk 185 55 55 22 240 2 27 cML_refit40_53_u rIL_refit40_53_u 782 26 61 12357058 550088290 = (12431951, 561888371) := by decide +kernel
private theorem refit40_53_u_9 : pluckerChunk 185 55 55 22 240 2 27 cML_refit40_53_u rIL_refit40_53_u 782 26 35 12431951 561888371 = (12431951, 561888371) := by decide +kernel
private theorem refit40_53_u_10 : pluckerChunk 185 55 55 22 240 2 27 cML_refit40_53_u rIL_refit40_53_u 782 26 9 12431951 561888371 = (12431951, 561888371) := by decide +kernel
private theorem refit40_53_u_11 : pluckerChunk 185 55 55 22 240 2 27 cML_refit40_53_u rIL_refit40_53_u 782 9 0 12431951 561888371 = (12431951, 561888371) := by decide +kernel
private theorem refit40_53_u : pluckerUGFast 185 55 55 22 240 2 = (12431951, 561888371) := by
  apply pluckerUGFast_of_chunk cMF_refit40_53_u root_refit40_53_u cm_refit40_53_u rl_refit40_53_u
  rw [show 55 + 240 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_u_0]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_u_1]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_u_2]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_u_3]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_u_4]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_u_5]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_u_6]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_u_7]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_u_8]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_u_9]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, refit40_53_u_10]
  exact refit40_53_u_11
theorem refit40_53_checked3101_3200 : proved 3101 3200 refit40_53 := by
  change skewCheck 3101 3200 572 2 ⟨135,185,55,55,22,35,106⟩ = true
  exact skewCheck_of_vals refit40_53_stats refit40_53_rank refit40_53_u refit40_53_v (by decide +kernel)

def refit40_54 : Device := ⟨⟨90,123,37,37,16,20,82⟩, 572, 2⟩
private theorem refit40_54_stats : triStatsFast 123 37 37 16 = (39457, 2779568, 935493) := by decide +kernel
private theorem refit40_54_rank_0 : triRankChunk 90 37 37 16 70 54 0 = 308149 := by decide +kernel
private theorem refit40_54_rank_1 : triRankChunk 90 37 37 16 54 0 308149 = 1040441 := by decide +kernel
private theorem refit40_54_rank : triRankFastB 90 123 37 37 16 = 1040441 := by
  apply triRankFastB_of_chunk
  rw [show 123 + 1 = 70 + 54 by decide, triRankChunk_add, Nat.zero_add, refit40_54_rank_0]
  exact refit40_54_rank_1
private def cML_refit40_54_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 254, 269, 283, 296, 308, 319, 329, 338, 346, 353, 359, 364, 368, 371, 373]
private def rIL_refit40_54_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362]
private theorem cMF_refit40_54_v : cFastB 37 37 16 160 37 37 = 374 := by decide +kernel
private theorem root_refit40_54_v : Nat.sqrt 374 = 19 := by decide +kernel
private theorem cm_refit40_54_v : buildCMid 37 37 16 160 (nmin (123 + 1) 37) 0 = cML_refit40_54_v := by decide +kernel
private theorem rl_refit40_54_v : buildRInf 20 374 200 1 = rIL_refit40_54_v := by decide +kernel
private theorem refit40_54_v_0 : pluckerChunk 123 37 37 16 160 20 19 cML_refit40_54_v rIL_refit40_54_v 374 26 171 0 0 = (158844, 3628680) := by decide +kernel
private theorem refit40_54_v_1 : pluckerChunk 123 37 37 16 160 20 19 cML_refit40_54_v rIL_refit40_54_v 374 26 145 158844 3628680 = (823598, 23016132) := by decide +kernel
private theorem refit40_54_v_2 : pluckerChunk 123 37 37 16 160 20 19 cML_refit40_54_v rIL_refit40_54_v 374 26 119 823598 23016132 = (1337852, 49702753) := by decide +kernel
private theorem refit40_54_v_3 : pluckerChunk 123 37 37 16 160 20 19 cML_refit40_54_v rIL_refit40_54_v 374 26 93 1337852 49702753 = (1599282, 69884170) := by decide +kernel
private theorem refit40_54_v_4 : pluckerChunk 123 37 37 16 160 20 19 cML_refit40_54_v rIL_refit40_54_v 374 26 67 1599282 69884170 = (1640509, 73984146) := by decide +kernel
private theorem refit40_54_v_5 : pluckerChunk 123 37 37 16 160 20 19 cML_refit40_54_v rIL_refit40_54_v 374 26 41 1640509 73984146 = (1640509, 73984146) := by decide +kernel
private theorem refit40_54_v_6 : pluckerChunk 123 37 37 16 160 20 19 cML_refit40_54_v rIL_refit40_54_v 374 26 15 1640509 73984146 = (1640509, 73984146) := by decide +kernel
private theorem refit40_54_v_7 : pluckerChunk 123 37 37 16 160 20 19 cML_refit40_54_v rIL_refit40_54_v 374 15 0 1640509 73984146 = (1640509, 73984146) := by decide +kernel
private theorem refit40_54_v : pluckerUGFast 123 37 37 16 160 20 = (1640509, 73984146) := by
  apply pluckerUGFast_of_chunk cMF_refit40_54_v root_refit40_54_v cm_refit40_54_v rl_refit40_54_v
  rw [show 37 + 160 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, refit40_54_v_0]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, refit40_54_v_1]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, refit40_54_v_2]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refit40_54_v_3]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refit40_54_v_4]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refit40_54_v_5]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refit40_54_v_6]
  exact refit40_54_v_7
private def cML_refit40_54_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 254, 269, 283, 296, 308, 319, 329, 338, 346, 353, 359, 364, 368, 371, 373]
private def rIL_refit40_54_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371]
private theorem cMF_refit40_54_u : cFastB 37 37 16 160 37 37 = 374 := by decide +kernel
private theorem root_refit40_54_u : Nat.sqrt 374 = 19 := by decide +kernel
private theorem cm_refit40_54_u : buildCMid 37 37 16 160 (nmin (123 + 1) 37) 0 = cML_refit40_54_u := by decide +kernel
private theorem rl_refit40_54_u : buildRInf 2 374 200 1 = rIL_refit40_54_u := by decide +kernel
private theorem refit40_54_u_0 : pluckerChunk 123 37 37 16 160 2 19 cML_refit40_54_u rIL_refit40_54_u 374 26 171 0 0 = (189966, 919302) := by decide +kernel
private theorem refit40_54_u_1 : pluckerChunk 123 37 37 16 160 2 19 cML_refit40_54_u rIL_refit40_54_u 374 26 145 189966 919302 = (1027440, 8723121) := by decide +kernel
private theorem refit40_54_u_2 : pluckerChunk 123 37 37 16 160 2 19 cML_refit40_54_u rIL_refit40_54_u 374 26 119 1027440 8723121 = (1780226, 29319932) := by decide +kernel
private theorem refit40_54_u_3 : pluckerChunk 123 37 37 16 160 2 19 cML_refit40_54_u rIL_refit40_54_u 374 26 93 1780226 29319932 = (2282312, 55764415) := by decide +kernel
private theorem refit40_54_u_4 : pluckerChunk 123 37 37 16 160 2 19 cML_refit40_54_u rIL_refit40_54_u 374 26 67 2282312 55764415 = (2531914, 75102508) := by decide +kernel
private theorem refit40_54_u_5 : pluckerChunk 123 37 37 16 160 2 19 cML_refit40_54_u rIL_refit40_54_u 374 26 41 2531914 75102508 = (2575425, 79419057) := by decide +kernel
private theorem refit40_54_u_6 : pluckerChunk 123 37 37 16 160 2 19 cML_refit40_54_u rIL_refit40_54_u 374 26 15 2575425 79419057 = (2575425, 79419057) := by decide +kernel
private theorem refit40_54_u_7 : pluckerChunk 123 37 37 16 160 2 19 cML_refit40_54_u rIL_refit40_54_u 374 15 0 2575425 79419057 = (2575425, 79419057) := by decide +kernel
private theorem refit40_54_u : pluckerUGFast 123 37 37 16 160 2 = (2575425, 79419057) := by
  apply pluckerUGFast_of_chunk cMF_refit40_54_u root_refit40_54_u cm_refit40_54_u rl_refit40_54_u
  rw [show 37 + 160 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, refit40_54_u_0]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, refit40_54_u_1]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, refit40_54_u_2]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refit40_54_u_3]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refit40_54_u_4]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refit40_54_u_5]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refit40_54_u_6]
  exact refit40_54_u_7
theorem refit40_54_checked3101_3200 : proved 3101 3200 refit40_54 := by
  change skewCheck 3101 3200 572 2 ⟨90,123,37,37,16,20,82⟩ = true
  exact skewCheck_of_vals refit40_54_stats refit40_54_rank refit40_54_u refit40_54_v (by decide +kernel)

def refit40_55 : Device := ⟨⟨79,108,32,32,13,14,74⟩, 572, 2⟩
private theorem refit40_55_stats : triStatsFast 108 32 32 13 = (26040, 1607550, 529725) := by decide +kernel
private theorem refit40_55_rank_0 : triRankChunk 79 32 32 13 70 39 0 = 263231 := by decide +kernel
private theorem refit40_55_rank_1 : triRankChunk 79 32 32 13 39 0 263231 = 605041 := by decide +kernel
private theorem refit40_55_rank : triRankFastB 79 108 32 32 13 = 605041 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, refit40_55_rank_0]
  exact refit40_55_rank_1
private def cML_refit40_55_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_refit40_55_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261]
private theorem cMF_refit40_55_v : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_refit40_55_v : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_refit40_55_v : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_refit40_55_v := by decide +kernel
private theorem rl_refit40_55_v : buildRInf 14 280 200 1 = rIL_refit40_55_v := by decide +kernel
private theorem refit40_55_v_0 : pluckerChunk 108 32 32 13 140 14 16 cML_refit40_55_v rIL_refit40_55_v 280 26 146 0 0 = (143283, 2413977) := by decide +kernel
private theorem refit40_55_v_1 : pluckerChunk 108 32 32 13 140 14 16 cML_refit40_55_v rIL_refit40_55_v 280 26 120 143283 2413977 = (613245, 14434078) := by decide +kernel
private theorem refit40_55_v_2 : pluckerChunk 108 32 32 13 140 14 16 cML_refit40_55_v rIL_refit40_55_v 280 26 94 613245 14434078 = (918615, 29715188) := by decide +kernel
private theorem refit40_55_v_3 : pluckerChunk 108 32 32 13 140 14 16 cML_refit40_55_v rIL_refit40_55_v 280 26 68 918615 29715188 = (1035330, 38402819) := by decide +kernel
private theorem refit40_55_v_4 : pluckerChunk 108 32 32 13 140 14 16 cML_refit40_55_v rIL_refit40_55_v 280 26 42 1035330 38402819 = (1038920, 38747479) := by decide +kernel
private theorem refit40_55_v_5 : pluckerChunk 108 32 32 13 140 14 16 cML_refit40_55_v rIL_refit40_55_v 280 26 16 1038920 38747479 = (1038920, 38747479) := by decide +kernel
private theorem refit40_55_v_6 : pluckerChunk 108 32 32 13 140 14 16 cML_refit40_55_v rIL_refit40_55_v 280 16 0 1038920 38747479 = (1038920, 38747479) := by decide +kernel
private theorem refit40_55_v : pluckerUGFast 108 32 32 13 140 14 = (1038920, 38747479) := by
  apply pluckerUGFast_of_chunk cMF_refit40_55_v root_refit40_55_v cm_refit40_55_v rl_refit40_55_v
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, refit40_55_v_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, refit40_55_v_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, refit40_55_v_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, refit40_55_v_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, refit40_55_v_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, refit40_55_v_5]
  exact refit40_55_v_6
private def cML_refit40_55_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_refit40_55_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263]
private theorem cMF_refit40_55_u : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_refit40_55_u : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_refit40_55_u : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_refit40_55_u := by decide +kernel
private theorem rl_refit40_55_u : buildRInf 2 280 200 1 = rIL_refit40_55_u := by decide +kernel
private theorem refit40_55_u_0 : pluckerChunk 108 32 32 13 140 2 16 cML_refit40_55_u rIL_refit40_55_u 280 26 146 0 0 = (164031, 794457) := by decide +kernel
private theorem refit40_55_u_1 : pluckerChunk 108 32 32 13 140 2 16 cML_refit40_55_u rIL_refit40_55_u 280 26 120 164031 794457 = (736296, 7209013) := by decide +kernel
private theorem refit40_55_u_2 : pluckerChunk 108 32 32 13 140 2 16 cML_refit40_55_u rIL_refit40_55_u 280 26 94 736296 7209013 = (1167726, 21337671) := by decide +kernel
private theorem refit40_55_u_3 : pluckerChunk 108 32 32 13 140 2 16 cML_refit40_55_u rIL_refit40_55_u 280 26 68 1167726 21337671 = (1409942, 35376007) := by decide +kernel
private theorem refit40_55_u_4 : pluckerChunk 108 32 32 13 140 2 16 cML_refit40_55_u rIL_refit40_55_u 280 26 42 1409942 35376007 = (1474759, 40608429) := by decide +kernel
private theorem refit40_55_u_5 : pluckerChunk 108 32 32 13 140 2 16 cML_refit40_55_u rIL_refit40_55_u 280 26 16 1474759 40608429 = (1475088, 40642038) := by decide +kernel
private theorem refit40_55_u_6 : pluckerChunk 108 32 32 13 140 2 16 cML_refit40_55_u rIL_refit40_55_u 280 16 0 1475088 40642038 = (1475088, 40642038) := by decide +kernel
private theorem refit40_55_u : pluckerUGFast 108 32 32 13 140 2 = (1475088, 40642038) := by
  apply pluckerUGFast_of_chunk cMF_refit40_55_u root_refit40_55_u cm_refit40_55_u rl_refit40_55_u
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, refit40_55_u_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, refit40_55_u_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, refit40_55_u_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, refit40_55_u_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, refit40_55_u_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, refit40_55_u_5]
  exact refit40_55_u_6
theorem refit40_55_checked3101_3200 : proved 3101 3200 refit40_55 := by
  change skewCheck 3101 3200 572 2 ⟨79,108,32,32,13,14,74⟩ = true
  exact skewCheck_of_vals refit40_55_stats refit40_55_rank refit40_55_u refit40_55_v (by decide +kernel)

def refit40_56 : Device := ⟨⟨50,68,20,20,7,6,72⟩, 190, 0⟩
private theorem refit40_56_stats : triStatsFast 68 20 20 7 = (6608, 256508, 81844) := by decide +kernel
private theorem refit40_56_rank_0 : triRankChunk 50 20 20 7 69 0 0 = 98699 := by decide +kernel
private theorem refit40_56_rank : triRankFastB 50 68 20 20 7 = 98699 := by
  apply triRankFastB_of_chunk
  exact refit40_56_rank_0
private def cML_refit40_56_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refit40_56_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106]
private theorem cMF_refit40_56_v : cFastB 20 20 7 88 20 20 = 112 := by decide +kernel
private theorem root_refit40_56_v : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refit40_56_v : buildCMid 20 20 7 88 (nmin (68 + 1) 20) 0 = cML_refit40_56_v := by decide +kernel
private theorem rl_refit40_56_v : buildRInf 6 112 200 1 = rIL_refit40_56_v := by decide +kernel
private theorem refit40_56_v_0 : pluckerChunk 68 20 20 7 88 6 10 cML_refit40_56_v rIL_refit40_56_v 112 26 82 0 0 = (75332, 738886) := by decide +kernel
private theorem refit40_56_v_1 : pluckerChunk 68 20 20 7 88 6 10 cML_refit40_56_v rIL_refit40_56_v 112 26 56 75332 738886 = (167060, 3113440) := by decide +kernel
private theorem refit40_56_v_2 : pluckerChunk 68 20 20 7 88 6 10 cML_refit40_56_v rIL_refit40_56_v 112 26 30 167060 3113440 = (186807, 4053063) := by decide +kernel
private theorem refit40_56_v_3 : pluckerChunk 68 20 20 7 88 6 10 cML_refit40_56_v rIL_refit40_56_v 112 26 4 186807 4053063 = (186807, 4053063) := by decide +kernel
private theorem refit40_56_v_4 : pluckerChunk 68 20 20 7 88 6 10 cML_refit40_56_v rIL_refit40_56_v 112 4 0 186807 4053063 = (186807, 4053063) := by decide +kernel
private theorem refit40_56_v : pluckerUGFast 68 20 20 7 88 6 = (186807, 4053063) := by
  apply pluckerUGFast_of_chunk cMF_refit40_56_v root_refit40_56_v cm_refit40_56_v rl_refit40_56_v
  rw [show 20 + 88 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, refit40_56_v_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, refit40_56_v_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, refit40_56_v_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, refit40_56_v_3]
  exact refit40_56_v_4
private def cML_refit40_56_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refit40_56_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem cMF_refit40_56_u : cFastB 20 20 7 88 20 20 = 112 := by decide +kernel
private theorem root_refit40_56_u : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refit40_56_u : buildCMid 20 20 7 88 (nmin (68 + 1) 20) 0 = cML_refit40_56_u := by decide +kernel
private theorem rl_refit40_56_u : buildRInf 0 112 200 1 = rIL_refit40_56_u := by decide +kernel
private theorem refit40_56_u_0 : pluckerChunk 68 20 20 7 88 0 10 cML_refit40_56_u rIL_refit40_56_u 112 26 82 0 0 = (85102, 279443) := by decide +kernel
private theorem refit40_56_u_1 : pluckerChunk 68 20 20 7 88 0 10 cML_refit40_56_u rIL_refit40_56_u 112 26 56 85102 279443 = (206882, 2223403) := by decide +kernel
private theorem refit40_56_u_2 : pluckerChunk 68 20 20 7 88 0 10 cML_refit40_56_u rIL_refit40_56_u 112 26 30 206882 2223403 = (254159, 4084657) := by decide +kernel
private theorem refit40_56_u_3 : pluckerChunk 68 20 20 7 88 0 10 cML_refit40_56_u rIL_refit40_56_u 112 26 4 254159 4084657 = (255789, 4180227) := by decide +kernel
private theorem refit40_56_u_4 : pluckerChunk 68 20 20 7 88 0 10 cML_refit40_56_u rIL_refit40_56_u 112 4 0 255789 4180227 = (255789, 4180227) := by decide +kernel
private theorem refit40_56_u : pluckerUGFast 68 20 20 7 88 0 = (255789, 4180227) := by
  apply pluckerUGFast_of_chunk cMF_refit40_56_u root_refit40_56_u cm_refit40_56_u rl_refit40_56_u
  rw [show 20 + 88 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, refit40_56_u_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, refit40_56_u_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, refit40_56_u_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, refit40_56_u_3]
  exact refit40_56_u_4
theorem refit40_56_checked3101_3200 : proved 3101 3200 refit40_56 := by
  change skewCheck 3101 3200 190 0 ⟨50,68,20,20,7,6,72⟩ = true
  exact skewCheck_of_vals refit40_56_stats refit40_56_rank refit40_56_u refit40_56_v (by decide +kernel)


end Koala7039.Projection.Cases
