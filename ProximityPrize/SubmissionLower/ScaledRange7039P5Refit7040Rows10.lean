import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows1
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP5_64 : Device := ⟨⟨31,42,12,12,5,0,153⟩, 155, 0⟩
private theorem refitP5_64_stats : triStatsFast 42 12 12 5 = (1776, 42428, 13409) := by decide +kernel
private theorem refitP5_64_rank_0 : triRankChunk 31 12 12 5 43 0 0 = 16755 := by decide +kernel
private theorem refitP5_64_rank : triRankFastB 31 42 12 12 5 = 16755 := by
  apply triRankFastB_of_chunk
  exact refitP5_64_rank_0
private def cML_refitP5_64_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_refitP5_64_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_refitP5_64_v : cFastB 12 12 5 54 12 12 = 48 := by decide +kernel
private theorem root_refitP5_64_v : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_refitP5_64_v : buildCMid 12 12 5 54 (nmin (42 + 1) 12) 0 = cML_refitP5_64_v := by decide +kernel
private theorem rl_refitP5_64_v : buildRInf 0 48 200 1 = rIL_refitP5_64_v := by decide +kernel
private theorem refitP5_64_v_0 : pluckerChunk 42 12 12 5 54 0 6 cML_refitP5_64_v rIL_refitP5_64_v 48 26 40 0 0 = (28043, 139483) := by decide +kernel
private theorem refitP5_64_v_1 : pluckerChunk 42 12 12 5 54 0 6 cML_refitP5_64_v rIL_refitP5_64_v 48 26 14 28043 139483 = (42404, 440623) := by decide +kernel
private theorem refitP5_64_v_2 : pluckerChunk 42 12 12 5 54 0 6 cML_refitP5_64_v rIL_refitP5_64_v 48 14 0 42404 440623 = (42428, 441579) := by decide +kernel
private theorem refitP5_64_v : pluckerUGFast 42 12 12 5 54 0 = (42428, 441579) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_64_v root_refitP5_64_v cm_refitP5_64_v rl_refitP5_64_v
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refitP5_64_v_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refitP5_64_v_1]
  exact refitP5_64_v_2
theorem refitP5_64_checked2601_2900 : proved 2601 2900 refitP5_64 := by
  change skewCheck 2601 2900 155 0 ⟨31,42,12,12,5,0,153⟩ = true
  exact skewCheck_of_vals refitP5_64_stats refitP5_64_rank refitP5_64_v refitP5_64_v (by decide +kernel)

def refitP5_65 : Device := ⟨⟨52,71,21,21,8,9,144⟩, 189, 0⟩
private theorem refitP5_65_stats : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem refitP5_65_rank_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem refitP5_65_rank_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
private theorem refitP5_65_rank : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, refitP5_65_rank_0]
  exact refitP5_65_rank_1
private def cML_refitP5_65_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_refitP5_65_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121]
private theorem cMF_refitP5_65_v : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_refitP5_65_v : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_refitP5_65_v : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_refitP5_65_v := by decide +kernel
private theorem rl_refitP5_65_v : buildRInf 9 126 200 1 = rIL_refitP5_65_v := by decide +kernel
private theorem refitP5_65_v_0 : pluckerChunk 71 21 21 8 92 9 11 cML_refitP5_65_v rIL_refitP5_65_v 126 26 87 0 0 = (79624, 1000668) := by decide +kernel
private theorem refitP5_65_v_1 : pluckerChunk 71 21 21 8 92 9 11 cML_refitP5_65_v rIL_refitP5_65_v 126 26 61 79624 1000668 = (183442, 3932077) := by decide +kernel
private theorem refitP5_65_v_2 : pluckerChunk 71 21 21 8 92 9 11 cML_refitP5_65_v rIL_refitP5_65_v 126 26 35 183442 3932077 = (206060, 5063397) := by decide +kernel
private theorem refitP5_65_v_3 : pluckerChunk 71 21 21 8 92 9 11 cML_refitP5_65_v rIL_refitP5_65_v 126 26 9 206060 5063397 = (206060, 5063397) := by decide +kernel
private theorem refitP5_65_v_4 : pluckerChunk 71 21 21 8 92 9 11 cML_refitP5_65_v rIL_refitP5_65_v 126 9 0 206060 5063397 = (206060, 5063397) := by decide +kernel
private theorem refitP5_65_v : pluckerUGFast 71 21 21 8 92 9 = (206060, 5063397) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_65_v root_refitP5_65_v cm_refitP5_65_v rl_refitP5_65_v
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, refitP5_65_v_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, refitP5_65_v_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, refitP5_65_v_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, refitP5_65_v_3]
  exact refitP5_65_v_4
private def cML_refitP5_65_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_refitP5_65_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_refitP5_65_u : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_refitP5_65_u : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_refitP5_65_u : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_refitP5_65_u := by decide +kernel
private theorem rl_refitP5_65_u : buildRInf 0 126 200 1 = rIL_refitP5_65_u := by decide +kernel
private theorem refitP5_65_u_0 : pluckerChunk 71 21 21 8 92 0 11 cML_refitP5_65_u rIL_refitP5_65_u 126 26 87 0 0 = (94516, 294947) := by decide +kernel
private theorem refitP5_65_u_1 : pluckerChunk 71 21 21 8 92 0 11 cML_refitP5_65_u rIL_refitP5_65_u 126 26 61 94516 294947 = (243598, 2520412) := by decide +kernel
private theorem refitP5_65_u_2 : pluckerChunk 71 21 21 8 92 0 11 cML_refitP5_65_u rIL_refitP5_65_u 126 26 35 243598 2520412 = (309172, 5050697) := by decide +kernel
private theorem refitP5_65_u_3 : pluckerChunk 71 21 21 8 92 0 11 cML_refitP5_65_u rIL_refitP5_65_u 126 26 9 309172 5050697 = (313918, 5326452) := by decide +kernel
private theorem refitP5_65_u_4 : pluckerChunk 71 21 21 8 92 0 11 cML_refitP5_65_u rIL_refitP5_65_u 126 9 0 313918 5326452 = (313918, 5326452) := by decide +kernel
private theorem refitP5_65_u : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_65_u root_refitP5_65_u cm_refitP5_65_u rl_refitP5_65_u
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, refitP5_65_u_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, refitP5_65_u_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, refitP5_65_u_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, refitP5_65_u_3]
  exact refitP5_65_u_4
theorem refitP5_65_checked2601_2900 : proved 2601 2900 refitP5_65 := by
  change skewCheck 2601 2900 189 0 ⟨52,71,21,21,8,9,144⟩ = true
  exact skewCheck_of_vals refitP5_65_stats refitP5_65_rank refitP5_65_u refitP5_65_v (by decide +kernel)

def refitP5_66 : Device := ⟨⟨59,81,23,23,8,15,256⟩, 265, 0⟩
private theorem refitP5_66_stats : triStatsFast 81 23 23 8 = (10152, 467520, 144876) := by decide +kernel
private theorem refitP5_66_rank_0 : triRankChunk 59 23 23 8 70 12 0 = 159312 := by decide +kernel
private theorem refitP5_66_rank_1 : triRankChunk 59 23 23 8 12 0 159312 = 177300 := by decide +kernel
private theorem refitP5_66_rank : triRankFastB 59 81 23 23 8 = 177300 := by
  apply triRankFastB_of_chunk
  rw [show 81 + 1 = 70 + 12 by decide, triRankChunk_add, Nat.zero_add, refitP5_66_rank_0]
  exact refitP5_66_rank_1
private def cML_refitP5_66_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_refitP5_66_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127]
private theorem cMF_refitP5_66_v : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_refitP5_66_v : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_refitP5_66_v : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_refitP5_66_v := by decide +kernel
private theorem rl_refitP5_66_v : buildRInf 15 144 200 1 = rIL_refitP5_66_v := by decide +kernel
private theorem refitP5_66_v_0 : pluckerChunk 81 23 23 8 104 15 12 cML_refitP5_66_v rIL_refitP5_66_v 144 26 101 0 0 = (89352, 1629689) := by decide +kernel
private theorem refitP5_66_v_1 : pluckerChunk 81 23 23 8 104 15 12 cML_refitP5_66_v rIL_refitP5_66_v 144 26 75 89352 1629689 = (224968, 6099479) := by decide +kernel
private theorem refitP5_66_v_2 : pluckerChunk 81 23 23 8 104 15 12 cML_refitP5_66_v rIL_refitP5_66_v 144 26 49 224968 6099479 = (264536, 8315178) := by decide +kernel
private theorem refitP5_66_v_3 : pluckerChunk 81 23 23 8 104 15 12 cML_refitP5_66_v rIL_refitP5_66_v 144 26 23 264536 8315178 = (264553, 8316519) := by decide +kernel
private theorem refitP5_66_v_4 : pluckerChunk 81 23 23 8 104 15 12 cML_refitP5_66_v rIL_refitP5_66_v 144 23 0 264553 8316519 = (264553, 8316519) := by decide +kernel
private theorem refitP5_66_v : pluckerUGFast 81 23 23 8 104 15 = (264553, 8316519) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_66_v root_refitP5_66_v cm_refitP5_66_v rl_refitP5_66_v
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, refitP5_66_v_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, refitP5_66_v_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, refitP5_66_v_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, refitP5_66_v_3]
  exact refitP5_66_v_4
private def cML_refitP5_66_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_refitP5_66_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132]
private theorem cMF_refitP5_66_u : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_refitP5_66_u : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_refitP5_66_u : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_refitP5_66_u := by decide +kernel
private theorem rl_refitP5_66_u : buildRInf 0 144 200 1 = rIL_refitP5_66_u := by decide +kernel
private theorem refitP5_66_u_0 : pluckerChunk 81 23 23 8 104 0 12 cML_refitP5_66_u rIL_refitP5_66_u 144 26 101 0 0 = (114211, 344138) := by decide +kernel
private theorem refitP5_66_u_1 : pluckerChunk 81 23 23 8 104 0 12 cML_refitP5_66_u rIL_refitP5_66_u 144 26 75 114211 344138 = (324320, 3211804) := by decide +kernel
private theorem refitP5_66_u_2 : pluckerChunk 81 23 23 8 104 0 12 cML_refitP5_66_u rIL_refitP5_66_u 144 26 49 324320 3211804 = (440436, 7578868) := by decide +kernel
private theorem refitP5_66_u_3 : pluckerChunk 81 23 23 8 104 0 12 cML_refitP5_66_u rIL_refitP5_66_u 144 26 23 440436 7578868 = (466072, 9100510) := by decide +kernel
private theorem refitP5_66_u_4 : pluckerChunk 81 23 23 8 104 0 12 cML_refitP5_66_u rIL_refitP5_66_u 144 23 0 466072 9100510 = (466072, 9100510) := by decide +kernel
private theorem refitP5_66_u : pluckerUGFast 81 23 23 8 104 0 = (466072, 9100510) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_66_u root_refitP5_66_u cm_refitP5_66_u rl_refitP5_66_u
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, refitP5_66_u_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, refitP5_66_u_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, refitP5_66_u_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, refitP5_66_u_3]
  exact refitP5_66_u_4
theorem refitP5_66_checked2601_2900 : proved 2601 2900 refitP5_66 := by
  change skewCheck 2601 2900 265 0 ⟨59,81,23,23,8,15,256⟩ = true
  exact skewCheck_of_vals refitP5_66_stats refitP5_66_rank refitP5_66_u refitP5_66_v (by decide +kernel)

def refitP5_67 : Device := ⟨⟨125,171,52,52,21,73,304⟩, 559, 1⟩
private theorem refitP5_67_stats : triStatsFast 171 52 52 21 = (102784, 10080048, 3404698) := by decide +kernel
private theorem refitP5_67_rank_0 : triRankChunk 125 52 52 21 70 102 0 = 396275 := by decide +kernel
private theorem refitP5_67_rank_1 : triRankChunk 125 52 52 21 70 32 396275 = 3155135 := by decide +kernel
private theorem refitP5_67_rank_2 : triRankChunk 125 52 52 21 32 0 3155135 = 3742832 := by decide +kernel
private theorem refitP5_67_rank : triRankFastB 125 171 52 52 21 = 3742832 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 70 + 102 by decide, triRankChunk_add, Nat.zero_add, refitP5_67_rank_0]
  rw [show 102 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, refitP5_67_rank_1]
  exact refitP5_67_rank_2
private def cML_refitP5_67_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_refitP5_67_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675]
private theorem cMF_refitP5_67_v : cFastB 52 52 21 223 52 52 = 704 := by decide +kernel
private theorem root_refitP5_67_v : Nat.sqrt 704 = 26 := by decide +kernel
private theorem cm_refitP5_67_v : buildCMid 52 52 21 223 (nmin (171 + 1) 52) 0 = cML_refitP5_67_v := by decide +kernel
private theorem rl_refitP5_67_v : buildRInf 73 704 200 1 = rIL_refitP5_67_v := by decide +kernel
private theorem refitP5_67_v_0 : pluckerChunk 171 52 52 21 223 73 26 cML_refitP5_67_v rIL_refitP5_67_v 704 26 249 0 0 = (150199, 11392002) := by decide +kernel
private theorem refitP5_67_v_1 : pluckerChunk 171 52 52 21 223 73 26 cML_refitP5_67_v rIL_refitP5_67_v 704 26 223 150199 11392002 = (950383, 74301286) := by decide +kernel
private theorem refitP5_67_v_2 : pluckerChunk 171 52 52 21 223 73 26 cML_refitP5_67_v rIL_refitP5_67_v 704 26 197 950383 74301286 = (1928387, 164467767) := by decide +kernel
private theorem refitP5_67_v_3 : pluckerChunk 171 52 52 21 223 73 26 cML_refitP5_67_v rIL_refitP5_67_v 704 26 171 1928387 164467767 = (2430398, 223632762) := by decide +kernel
private theorem refitP5_67_v_4 : pluckerChunk 171 52 52 21 223 73 26 cML_refitP5_67_v rIL_refitP5_67_v 704 26 145 2430398 223632762 = (2521862, 236603498) := by decide +kernel
private theorem refitP5_67_v_5 : pluckerChunk 171 52 52 21 223 73 26 cML_refitP5_67_v rIL_refitP5_67_v 704 26 119 2521862 236603498 = (2521862, 236603498) := by decide +kernel
private theorem refitP5_67_v_6 : pluckerChunk 171 52 52 21 223 73 26 cML_refitP5_67_v rIL_refitP5_67_v 704 26 93 2521862 236603498 = (2521862, 236603498) := by decide +kernel
private theorem refitP5_67_v_7 : pluckerChunk 171 52 52 21 223 73 26 cML_refitP5_67_v rIL_refitP5_67_v 704 26 67 2521862 236603498 = (2521862, 236603498) := by decide +kernel
private theorem refitP5_67_v_8 : pluckerChunk 171 52 52 21 223 73 26 cML_refitP5_67_v rIL_refitP5_67_v 704 26 41 2521862 236603498 = (2521862, 236603498) := by decide +kernel
private theorem refitP5_67_v_9 : pluckerChunk 171 52 52 21 223 73 26 cML_refitP5_67_v rIL_refitP5_67_v 704 26 15 2521862 236603498 = (2521862, 236603498) := by decide +kernel
private theorem refitP5_67_v_10 : pluckerChunk 171 52 52 21 223 73 26 cML_refitP5_67_v rIL_refitP5_67_v 704 15 0 2521862 236603498 = (2521862, 236603498) := by decide +kernel
private theorem refitP5_67_v : pluckerUGFast 171 52 52 21 223 73 = (2521862, 236603498) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_67_v root_refitP5_67_v cm_refitP5_67_v rl_refitP5_67_v
  rw [show 52 + 223 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, refitP5_67_v_0]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, refitP5_67_v_1]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, refitP5_67_v_2]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, refitP5_67_v_3]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, refitP5_67_v_4]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, refitP5_67_v_5]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refitP5_67_v_6]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refitP5_67_v_7]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refitP5_67_v_8]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refitP5_67_v_9]
  exact refitP5_67_v_10
private def cML_refitP5_67_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_refitP5_67_u : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem cMF_refitP5_67_u : cFastB 52 52 21 223 52 52 = 704 := by decide +kernel
private theorem root_refitP5_67_u : Nat.sqrt 704 = 26 := by decide +kernel
private theorem cm_refitP5_67_u : buildCMid 52 52 21 223 (nmin (171 + 1) 52) 0 = cML_refitP5_67_u := by decide +kernel
private theorem rl_refitP5_67_u : buildRInf 1 704 200 1 = rIL_refitP5_67_u := by decide +kernel
private theorem refitP5_67_u_0 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_67_u rIL_refitP5_67_u 704 26 249 0 0 = (274687, 1052442) := by decide +kernel
private theorem refitP5_67_u_1 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_67_u rIL_refitP5_67_u 704 26 223 274687 1052442 = (1863939, 11328313) := by decide +kernel
private theorem refitP5_67_u_2 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_67_u rIL_refitP5_67_u 704 26 197 1863939 11328313 = (4272595, 46053735) := by decide +kernel
private theorem refitP5_67_u_3 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_67_u rIL_refitP5_67_u 704 26 171 4272595 46053735 = (6308429, 115759717) := by decide +kernel
private theorem refitP5_67_u_4 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_67_u rIL_refitP5_67_u 704 26 145 6308429 115759717 = (7875293, 209112275) := by decide +kernel
private theorem refitP5_67_u_5 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_67_u rIL_refitP5_67_u 704 26 119 7875293 209112275 = (8966253, 302086273) := by decide +kernel
private theorem refitP5_67_u_6 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_67_u rIL_refitP5_67_u 704 26 93 8966253 302086273 = (9582110, 370034772) := by decide +kernel
private theorem refitP5_67_u_7 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_67_u rIL_refitP5_67_u 704 26 67 9582110 370034772 = (9776967, 396164558) := by decide +kernel
private theorem refitP5_67_u_8 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_67_u rIL_refitP5_67_u 704 26 41 9776967 396164558 = (9784498, 397341115) := by decide +kernel
private theorem refitP5_67_u_9 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_67_u rIL_refitP5_67_u 704 26 15 9784498 397341115 = (9784498, 397341115) := by decide +kernel
private theorem refitP5_67_u_10 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_67_u rIL_refitP5_67_u 704 15 0 9784498 397341115 = (9784498, 397341115) := by decide +kernel
private theorem refitP5_67_u : pluckerUGFast 171 52 52 21 223 1 = (9784498, 397341115) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_67_u root_refitP5_67_u cm_refitP5_67_u rl_refitP5_67_u
  rw [show 52 + 223 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, refitP5_67_u_0]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, refitP5_67_u_1]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, refitP5_67_u_2]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, refitP5_67_u_3]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, refitP5_67_u_4]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, refitP5_67_u_5]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refitP5_67_u_6]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refitP5_67_u_7]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refitP5_67_u_8]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refitP5_67_u_9]
  exact refitP5_67_u_10
theorem refitP5_67_checked2601_2900 : proved 2601 2900 refitP5_67 := by
  change skewCheck 2601 2900 559 1 ⟨125,171,52,52,21,73,304⟩ = true
  exact skewCheck_of_vals refitP5_67_stats refitP5_67_rank refitP5_67_u refitP5_67_v (by decide +kernel)

def refitP5_68 : Device := ⟨⟨125,171,52,52,21,52,142⟩, 559, 1⟩
private theorem refitP5_68_stats : triStatsFast 171 52 52 21 = (102784, 10080048, 3404698) := by decide +kernel
private theorem refitP5_68_rank_0 : triRankChunk 125 52 52 21 70 102 0 = 396275 := by decide +kernel
private theorem refitP5_68_rank_1 : triRankChunk 125 52 52 21 70 32 396275 = 3155135 := by decide +kernel
private theorem refitP5_68_rank_2 : triRankChunk 125 52 52 21 32 0 3155135 = 3742832 := by decide +kernel
private theorem refitP5_68_rank : triRankFastB 125 171 52 52 21 = 3742832 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 70 + 102 by decide, triRankChunk_add, Nat.zero_add, refitP5_68_rank_0]
  rw [show 102 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, refitP5_68_rank_1]
  exact refitP5_68_rank_2
private def cML_refitP5_68_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_refitP5_68_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675]
private theorem cMF_refitP5_68_v : cFastB 52 52 21 223 52 52 = 704 := by decide +kernel
private theorem root_refitP5_68_v : Nat.sqrt 704 = 26 := by decide +kernel
private theorem cm_refitP5_68_v : buildCMid 52 52 21 223 (nmin (171 + 1) 52) 0 = cML_refitP5_68_v := by decide +kernel
private theorem rl_refitP5_68_v : buildRInf 52 704 200 1 = rIL_refitP5_68_v := by decide +kernel
private theorem refitP5_68_v_0 : pluckerChunk 171 52 52 21 223 52 26 cML_refitP5_68_v rIL_refitP5_68_v 704 26 249 0 0 = (186508, 10228056) := by decide +kernel
private theorem refitP5_68_v_1 : pluckerChunk 171 52 52 21 223 52 26 cML_refitP5_68_v rIL_refitP5_68_v 704 26 223 186508 10228056 = (1216726, 69533467) := by decide +kernel
private theorem refitP5_68_v_2 : pluckerChunk 171 52 52 21 223 52 26 cML_refitP5_68_v rIL_refitP5_68_v 704 26 197 1216726 69533467 = (2579114, 166671780) := by decide +kernel
private theorem refitP5_68_v_3 : pluckerChunk 171 52 52 21 223 52 26 cML_refitP5_68_v rIL_refitP5_68_v 704 26 171 2579114 166671780 = (3465428, 252796026) := by decide +kernel
private theorem refitP5_68_v_4 : pluckerChunk 171 52 52 21 223 52 26 cML_refitP5_68_v rIL_refitP5_68_v 704 26 145 3465428 252796026 = (3876753, 303262933) := by decide +kernel
private theorem refitP5_68_v_5 : pluckerChunk 171 52 52 21 223 52 26 cML_refitP5_68_v rIL_refitP5_68_v 704 26 119 3876753 303262933 = (3925418, 310383337) := by decide +kernel
private theorem refitP5_68_v_6 : pluckerChunk 171 52 52 21 223 52 26 cML_refitP5_68_v rIL_refitP5_68_v 704 26 93 3925418 310383337 = (3925418, 310383337) := by decide +kernel
private theorem refitP5_68_v_7 : pluckerChunk 171 52 52 21 223 52 26 cML_refitP5_68_v rIL_refitP5_68_v 704 26 67 3925418 310383337 = (3925418, 310383337) := by decide +kernel
private theorem refitP5_68_v_8 : pluckerChunk 171 52 52 21 223 52 26 cML_refitP5_68_v rIL_refitP5_68_v 704 26 41 3925418 310383337 = (3925418, 310383337) := by decide +kernel
private theorem refitP5_68_v_9 : pluckerChunk 171 52 52 21 223 52 26 cML_refitP5_68_v rIL_refitP5_68_v 704 26 15 3925418 310383337 = (3925418, 310383337) := by decide +kernel
private theorem refitP5_68_v_10 : pluckerChunk 171 52 52 21 223 52 26 cML_refitP5_68_v rIL_refitP5_68_v 704 15 0 3925418 310383337 = (3925418, 310383337) := by decide +kernel
private theorem refitP5_68_v : pluckerUGFast 171 52 52 21 223 52 = (3925418, 310383337) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_68_v root_refitP5_68_v cm_refitP5_68_v rl_refitP5_68_v
  rw [show 52 + 223 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, refitP5_68_v_0]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, refitP5_68_v_1]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, refitP5_68_v_2]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, refitP5_68_v_3]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, refitP5_68_v_4]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, refitP5_68_v_5]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refitP5_68_v_6]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refitP5_68_v_7]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refitP5_68_v_8]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refitP5_68_v_9]
  exact refitP5_68_v_10
private def cML_refitP5_68_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_refitP5_68_u : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem cMF_refitP5_68_u : cFastB 52 52 21 223 52 52 = 704 := by decide +kernel
private theorem root_refitP5_68_u : Nat.sqrt 704 = 26 := by decide +kernel
private theorem cm_refitP5_68_u : buildCMid 52 52 21 223 (nmin (171 + 1) 52) 0 = cML_refitP5_68_u := by decide +kernel
private theorem rl_refitP5_68_u : buildRInf 1 704 200 1 = rIL_refitP5_68_u := by decide +kernel
private theorem refitP5_68_u_0 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_68_u rIL_refitP5_68_u 704 26 249 0 0 = (274687, 1052442) := by decide +kernel
private theorem refitP5_68_u_1 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_68_u rIL_refitP5_68_u 704 26 223 274687 1052442 = (1863939, 11328313) := by decide +kernel
private theorem refitP5_68_u_2 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_68_u rIL_refitP5_68_u 704 26 197 1863939 11328313 = (4272595, 46053735) := by decide +kernel
private theorem refitP5_68_u_3 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_68_u rIL_refitP5_68_u 704 26 171 4272595 46053735 = (6308429, 115759717) := by decide +kernel
private theorem refitP5_68_u_4 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_68_u rIL_refitP5_68_u 704 26 145 6308429 115759717 = (7875293, 209112275) := by decide +kernel
private theorem refitP5_68_u_5 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_68_u rIL_refitP5_68_u 704 26 119 7875293 209112275 = (8966253, 302086273) := by decide +kernel
private theorem refitP5_68_u_6 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_68_u rIL_refitP5_68_u 704 26 93 8966253 302086273 = (9582110, 370034772) := by decide +kernel
private theorem refitP5_68_u_7 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_68_u rIL_refitP5_68_u 704 26 67 9582110 370034772 = (9776967, 396164558) := by decide +kernel
private theorem refitP5_68_u_8 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_68_u rIL_refitP5_68_u 704 26 41 9776967 396164558 = (9784498, 397341115) := by decide +kernel
private theorem refitP5_68_u_9 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_68_u rIL_refitP5_68_u 704 26 15 9784498 397341115 = (9784498, 397341115) := by decide +kernel
private theorem refitP5_68_u_10 : pluckerChunk 171 52 52 21 223 1 26 cML_refitP5_68_u rIL_refitP5_68_u 704 15 0 9784498 397341115 = (9784498, 397341115) := by decide +kernel
private theorem refitP5_68_u : pluckerUGFast 171 52 52 21 223 1 = (9784498, 397341115) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_68_u root_refitP5_68_u cm_refitP5_68_u rl_refitP5_68_u
  rw [show 52 + 223 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, refitP5_68_u_0]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, refitP5_68_u_1]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, refitP5_68_u_2]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, refitP5_68_u_3]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, refitP5_68_u_4]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, refitP5_68_u_5]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refitP5_68_u_6]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refitP5_68_u_7]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refitP5_68_u_8]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refitP5_68_u_9]
  exact refitP5_68_u_10
theorem refitP5_68_checked2601_2900 : proved 2601 2900 refitP5_68 := by
  change skewCheck 2601 2900 559 1 ⟨125,171,52,52,21,52,142⟩ = true
  exact skewCheck_of_vals refitP5_68_stats refitP5_68_rank refitP5_68_u refitP5_68_v (by decide +kernel)

def refitP5_69 : Device := ⟨⟨115,157,47,47,19,47,145⟩, 559, 1⟩
private theorem refitP5_69_stats : triStatsFast 157 47 47 19 = (78010, 7010460, 2335560) := by decide +kernel
private theorem refitP5_69_rank_0 : triRankChunk 115 47 47 19 70 88 0 = 361333 := by decide +kernel
private theorem refitP5_69_rank_1 : triRankChunk 115 47 47 19 70 18 361333 = 2512884 := by decide +kernel
private theorem refitP5_69_rank_2 : triRankChunk 115 47 47 19 18 0 2512884 = 2629449 := by decide +kernel
private theorem refitP5_69_rank : triRankFastB 115 157 47 47 19 = 2629449 := by
  apply triRankFastB_of_chunk
  rw [show 157 + 1 = 70 + 88 by decide, triRankChunk_add, Nat.zero_add, refitP5_69_rank_0]
  rw [show 88 = 70 + 18 by decide, triRankChunk_add, Nat.zero_add, refitP5_69_rank_1]
  exact refitP5_69_rank_2
private def cML_refitP5_69_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 409, 427, 444, 460, 475, 489, 502, 514, 525, 535, 544, 552, 559, 565, 570, 574, 577, 579]
private def rIL_refitP5_69_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem cMF_refitP5_69_v : cFastB 47 47 19 204 47 47 = 580 := by decide +kernel
private theorem root_refitP5_69_v : Nat.sqrt 580 = 24 := by decide +kernel
private theorem cm_refitP5_69_v : buildCMid 47 47 19 204 (nmin (157 + 1) 47) 0 = cML_refitP5_69_v := by decide +kernel
private theorem rl_refitP5_69_v : buildRInf 47 580 200 1 = rIL_refitP5_69_v := by decide +kernel
private theorem refitP5_69_v_0 : pluckerChunk 157 47 47 19 204 47 24 cML_refitP5_69_v rIL_refitP5_69_v 580 26 225 0 0 = (170947, 8520364) := by decide +kernel
private theorem refitP5_69_v_1 : pluckerChunk 157 47 47 19 204 47 24 cML_refitP5_69_v rIL_refitP5_69_v 580 26 199 170947 8520364 = (1072528, 56392149) := by decide +kernel
private theorem refitP5_69_v_2 : pluckerChunk 157 47 47 19 204 47 24 cML_refitP5_69_v rIL_refitP5_69_v 580 26 173 1072528 56392149 = (2030602, 123987495) := by decide +kernel
private theorem refitP5_69_v_3 : pluckerChunk 157 47 47 19 204 47 24 cML_refitP5_69_v rIL_refitP5_69_v 580 26 147 2030602 123987495 = (2596596, 178473849) := by decide +kernel
private theorem refitP5_69_v_4 : pluckerChunk 157 47 47 19 204 47 24 cML_refitP5_69_v rIL_refitP5_69_v 580 26 121 2596596 178473849 = (2780510, 200717253) := by decide +kernel
private theorem refitP5_69_v_5 : pluckerChunk 157 47 47 19 204 47 24 cML_refitP5_69_v rIL_refitP5_69_v 580 26 95 2780510 200717253 = (2783558, 201160023) := by decide +kernel
private theorem refitP5_69_v_6 : pluckerChunk 157 47 47 19 204 47 24 cML_refitP5_69_v rIL_refitP5_69_v 580 26 69 2783558 201160023 = (2783558, 201160023) := by decide +kernel
private theorem refitP5_69_v_7 : pluckerChunk 157 47 47 19 204 47 24 cML_refitP5_69_v rIL_refitP5_69_v 580 26 43 2783558 201160023 = (2783558, 201160023) := by decide +kernel
private theorem refitP5_69_v_8 : pluckerChunk 157 47 47 19 204 47 24 cML_refitP5_69_v rIL_refitP5_69_v 580 26 17 2783558 201160023 = (2783558, 201160023) := by decide +kernel
private theorem refitP5_69_v_9 : pluckerChunk 157 47 47 19 204 47 24 cML_refitP5_69_v rIL_refitP5_69_v 580 17 0 2783558 201160023 = (2783558, 201160023) := by decide +kernel
private theorem refitP5_69_v : pluckerUGFast 157 47 47 19 204 47 = (2783558, 201160023) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_69_v root_refitP5_69_v cm_refitP5_69_v rl_refitP5_69_v
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, refitP5_69_v_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, refitP5_69_v_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, refitP5_69_v_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, refitP5_69_v_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, refitP5_69_v_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, refitP5_69_v_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, refitP5_69_v_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, refitP5_69_v_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, refitP5_69_v_8]
  exact refitP5_69_v_9
private def cML_refitP5_69_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 409, 427, 444, 460, 475, 489, 502, 514, 525, 535, 544, 552, 559, 565, 570, 574, 577, 579]
private def rIL_refitP5_69_u : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573]
private theorem cMF_refitP5_69_u : cFastB 47 47 19 204 47 47 = 580 := by decide +kernel
private theorem root_refitP5_69_u : Nat.sqrt 580 = 24 := by decide +kernel
private theorem cm_refitP5_69_u : buildCMid 47 47 19 204 (nmin (157 + 1) 47) 0 = cML_refitP5_69_u := by decide +kernel
private theorem rl_refitP5_69_u : buildRInf 1 580 200 1 = rIL_refitP5_69_u := by decide +kernel
private theorem refitP5_69_u_0 : pluckerChunk 157 47 47 19 204 1 24 cML_refitP5_69_u rIL_refitP5_69_u 580 26 225 0 0 = (250481, 960126) := by decide +kernel
private theorem refitP5_69_u_1 : pluckerChunk 157 47 47 19 204 1 24 cML_refitP5_69_u rIL_refitP5_69_u 580 26 199 250481 960126 = (1644829, 10252575) := by decide +kernel
private theorem refitP5_69_u_2 : pluckerChunk 157 47 47 19 204 1 24 cML_refitP5_69_u rIL_refitP5_69_u 580 26 173 1644829 10252575 = (3410725, 40694118) := by decide +kernel
private theorem refitP5_69_u_3 : pluckerChunk 157 47 47 19 204 1 24 cML_refitP5_69_u rIL_refitP5_69_u 580 26 147 3410725 40694118 = (4832814, 96867145) := by decide +kernel
private theorem refitP5_69_u_4 : pluckerChunk 157 47 47 19 204 1 24 cML_refitP5_69_u rIL_refitP5_69_u 580 26 121 4832814 96867145 = (5863662, 164030527) := by decide +kernel
private theorem refitP5_69_u_5 : pluckerChunk 157 47 47 19 204 1 24 cML_refitP5_69_u rIL_refitP5_69_u 580 26 95 5863662 164030527 = (6502430, 221869165) := by decide +kernel
private theorem refitP5_69_u_6 : pluckerChunk 157 47 47 19 204 1 24 cML_refitP5_69_u rIL_refitP5_69_u 580 26 69 6502430 221869165 = (6762729, 251743468) := by decide +kernel
private theorem refitP5_69_u_7 : pluckerChunk 157 47 47 19 204 1 24 cML_refitP5_69_u rIL_refitP5_69_u 580 26 43 6762729 251743468 = (6788734, 255290075) := by decide +kernel
private theorem refitP5_69_u_8 : pluckerChunk 157 47 47 19 204 1 24 cML_refitP5_69_u rIL_refitP5_69_u 580 26 17 6788734 255290075 = (6788734, 255290075) := by decide +kernel
private theorem refitP5_69_u_9 : pluckerChunk 157 47 47 19 204 1 24 cML_refitP5_69_u rIL_refitP5_69_u 580 17 0 6788734 255290075 = (6788734, 255290075) := by decide +kernel
private theorem refitP5_69_u : pluckerUGFast 157 47 47 19 204 1 = (6788734, 255290075) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_69_u root_refitP5_69_u cm_refitP5_69_u rl_refitP5_69_u
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, refitP5_69_u_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, refitP5_69_u_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, refitP5_69_u_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, refitP5_69_u_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, refitP5_69_u_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, refitP5_69_u_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, refitP5_69_u_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, refitP5_69_u_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, refitP5_69_u_8]
  exact refitP5_69_u_9
theorem refitP5_69_checked2601_2900 : proved 2601 2900 refitP5_69 := by
  change skewCheck 2601 2900 559 1 ⟨115,157,47,47,19,47,145⟩ = true
  exact skewCheck_of_vals refitP5_69_stats refitP5_69_rank refitP5_69_u refitP5_69_v (by decide +kernel)

def refitP5_70 : Device := ⟨⟨59,81,23,23,8,9,98⟩, 265, 0⟩
private theorem refitP5_70_stats : triStatsFast 81 23 23 8 = (10152, 467520, 144876) := by decide +kernel
private theorem refitP5_70_rank_0 : triRankChunk 59 23 23 8 70 12 0 = 159312 := by decide +kernel
private theorem refitP5_70_rank_1 : triRankChunk 59 23 23 8 12 0 159312 = 177300 := by decide +kernel
private theorem refitP5_70_rank : triRankFastB 59 81 23 23 8 = 177300 := by
  apply triRankFastB_of_chunk
  rw [show 81 + 1 = 70 + 12 by decide, triRankChunk_add, Nat.zero_add, refitP5_70_rank_0]
  exact refitP5_70_rank_1
private def cML_refitP5_70_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_refitP5_70_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137]
private theorem cMF_refitP5_70_v : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_refitP5_70_v : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_refitP5_70_v : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_refitP5_70_v := by decide +kernel
private theorem rl_refitP5_70_v : buildRInf 9 144 200 1 = rIL_refitP5_70_v := by decide +kernel
private theorem refitP5_70_v_0 : pluckerChunk 81 23 23 8 104 9 12 cML_refitP5_70_v rIL_refitP5_70_v 144 26 101 0 0 = (99168, 1212069) := by decide +kernel
private theorem refitP5_70_v_1 : pluckerChunk 81 23 23 8 104 9 12 cML_refitP5_70_v rIL_refitP5_70_v 144 26 75 99168 1212069 = (257689, 5495431) := by decide +kernel
private theorem refitP5_70_v_2 : pluckerChunk 81 23 23 8 104 9 12 cML_refitP5_70_v rIL_refitP5_70_v 144 26 49 257689 5495431 = (318948, 8633121) := by decide +kernel
private theorem refitP5_70_v_3 : pluckerChunk 81 23 23 8 104 9 12 cML_refitP5_70_v rIL_refitP5_70_v 144 26 23 318948 8633121 = (320493, 8743867) := by decide +kernel
private theorem refitP5_70_v_4 : pluckerChunk 81 23 23 8 104 9 12 cML_refitP5_70_v rIL_refitP5_70_v 144 23 0 320493 8743867 = (320493, 8743867) := by decide +kernel
private theorem refitP5_70_v : pluckerUGFast 81 23 23 8 104 9 = (320493, 8743867) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_70_v root_refitP5_70_v cm_refitP5_70_v rl_refitP5_70_v
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, refitP5_70_v_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, refitP5_70_v_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, refitP5_70_v_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, refitP5_70_v_3]
  exact refitP5_70_v_4
private def cML_refitP5_70_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_refitP5_70_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132]
private theorem cMF_refitP5_70_u : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_refitP5_70_u : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_refitP5_70_u : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_refitP5_70_u := by decide +kernel
private theorem rl_refitP5_70_u : buildRInf 0 144 200 1 = rIL_refitP5_70_u := by decide +kernel
private theorem refitP5_70_u_0 : pluckerChunk 81 23 23 8 104 0 12 cML_refitP5_70_u rIL_refitP5_70_u 144 26 101 0 0 = (114211, 344138) := by decide +kernel
private theorem refitP5_70_u_1 : pluckerChunk 81 23 23 8 104 0 12 cML_refitP5_70_u rIL_refitP5_70_u 144 26 75 114211 344138 = (324320, 3211804) := by decide +kernel
private theorem refitP5_70_u_2 : pluckerChunk 81 23 23 8 104 0 12 cML_refitP5_70_u rIL_refitP5_70_u 144 26 49 324320 3211804 = (440436, 7578868) := by decide +kernel
private theorem refitP5_70_u_3 : pluckerChunk 81 23 23 8 104 0 12 cML_refitP5_70_u rIL_refitP5_70_u 144 26 23 440436 7578868 = (466072, 9100510) := by decide +kernel
private theorem refitP5_70_u_4 : pluckerChunk 81 23 23 8 104 0 12 cML_refitP5_70_u rIL_refitP5_70_u 144 23 0 466072 9100510 = (466072, 9100510) := by decide +kernel
private theorem refitP5_70_u : pluckerUGFast 81 23 23 8 104 0 = (466072, 9100510) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_70_u root_refitP5_70_u cm_refitP5_70_u rl_refitP5_70_u
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, refitP5_70_u_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, refitP5_70_u_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, refitP5_70_u_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, refitP5_70_u_3]
  exact refitP5_70_u_4
theorem refitP5_70_checked2601_2900 : proved 2601 2900 refitP5_70 := by
  change skewCheck 2601 2900 265 0 ⟨59,81,23,23,8,9,98⟩ = true
  exact skewCheck_of_vals refitP5_70_stats refitP5_70_rank refitP5_70_u refitP5_70_v (by decide +kernel)


end Koala7039.Projection.Cases
