import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows12
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP5_8 : Device := ⟨⟨54,74,22,22,9,3,123⟩, 25000, 7⟩
private theorem refitP5_8_stats : triStatsFast 74 22 22 9 = (8960, 379085, 124890) := by decide +kernel
private theorem refitP5_8_rank_0 : triRankChunk 54 22 22 9 70 5 0 = 140714 := by decide +kernel
private theorem refitP5_8_rank_1 : triRankChunk 54 22 22 9 5 0 140714 = 142499 := by decide +kernel
private theorem refitP5_8_rank : triRankFastB 54 74 22 22 9 = 142499 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, refitP5_8_rank_0]
  exact refitP5_8_rank_1
private def cML_refitP5_8_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_refitP5_8_v : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138]
private theorem cMF_refitP5_8_v : cFastB 22 22 9 96 22 22 = 140 := by decide +kernel
private theorem root_refitP5_8_v : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_refitP5_8_v : buildCMid 22 22 9 96 (nmin (74 + 1) 22) 0 = cML_refitP5_8_v := by decide +kernel
private theorem rl_refitP5_8_v : buildRInf 3 140 200 1 = rIL_refitP5_8_v := by decide +kernel
private theorem refitP5_8_v_0 : pluckerChunk 74 22 22 9 96 3 11 cML_refitP5_8_v rIL_refitP5_8_v 140 26 92 0 0 = (98038, 603208) := by decide +kernel
private theorem refitP5_8_v_1 : pluckerChunk 74 22 22 9 96 3 11 cML_refitP5_8_v rIL_refitP5_8_v 140 26 66 98038 603208 = (254825, 3694742) := by decide +kernel
private theorem refitP5_8_v_2 : pluckerChunk 74 22 22 9 96 3 11 cML_refitP5_8_v rIL_refitP5_8_v 140 26 40 254825 3694742 = (317526, 6431942) := by decide +kernel
private theorem refitP5_8_v_3 : pluckerChunk 74 22 22 9 96 3 11 cML_refitP5_8_v rIL_refitP5_8_v 140 26 14 317526 6431942 = (320098, 6594683) := by decide +kernel
private theorem refitP5_8_v_4 : pluckerChunk 74 22 22 9 96 3 11 cML_refitP5_8_v rIL_refitP5_8_v 140 14 0 320098 6594683 = (320098, 6594683) := by decide +kernel
private theorem refitP5_8_v : pluckerUGFast 74 22 22 9 96 3 = (320098, 6594683) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_8_v root_refitP5_8_v cm_refitP5_8_v rl_refitP5_8_v
  rw [show 22 + 96 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, refitP5_8_v_0]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, refitP5_8_v_1]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refitP5_8_v_2]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refitP5_8_v_3]
  exact refitP5_8_v_4
private def cML_refitP5_8_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_refitP5_8_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem cMF_refitP5_8_u : cFastB 22 22 9 96 22 22 = 140 := by decide +kernel
private theorem root_refitP5_8_u : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_refitP5_8_u : buildCMid 22 22 9 96 (nmin (74 + 1) 22) 0 = cML_refitP5_8_u := by decide +kernel
private theorem rl_refitP5_8_u : buildRInf 7 140 200 1 = rIL_refitP5_8_u := by decide +kernel
private theorem refitP5_8_u_0 : pluckerChunk 74 22 22 9 96 7 11 cML_refitP5_8_u rIL_refitP5_8_u 140 26 92 0 0 = (91297, 937266) := by decide +kernel
private theorem refitP5_8_u_1 : pluckerChunk 74 22 22 9 96 7 11 cML_refitP5_8_u rIL_refitP5_8_u 140 26 66 91297 937266 = (227610, 4373077) := by decide +kernel
private theorem refitP5_8_u_2 : pluckerChunk 74 22 22 9 96 7 11 cML_refitP5_8_u rIL_refitP5_8_u 140 26 40 227610 4373077 = (270198, 6435286) := by decide +kernel
private theorem refitP5_8_u_3 : pluckerChunk 74 22 22 9 96 7 11 cML_refitP5_8_u rIL_refitP5_8_u 140 26 14 270198 6435286 = (270338, 6445031) := by decide +kernel
private theorem refitP5_8_u_4 : pluckerChunk 74 22 22 9 96 7 11 cML_refitP5_8_u rIL_refitP5_8_u 140 14 0 270338 6445031 = (270338, 6445031) := by decide +kernel
private theorem refitP5_8_u : pluckerUGFast 74 22 22 9 96 7 = (270338, 6445031) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_8_u root_refitP5_8_u cm_refitP5_8_u rl_refitP5_8_u
  rw [show 22 + 96 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, refitP5_8_u_0]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, refitP5_8_u_1]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refitP5_8_u_2]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refitP5_8_u_3]
  exact refitP5_8_u_4
theorem refitP5_8_checked2601_2900 : proved 2601 2900 refitP5_8 := by
  change skewCheck 2601 2900 25000 7 ⟨54,74,22,22,9,3,123⟩ = true
  exact skewCheck_of_vals refitP5_8_stats refitP5_8_rank refitP5_8_u refitP5_8_v (by decide +kernel)

def refitP5_9 : Device := ⟨⟨55,75,22,22,8,2,122⟩, 8500000, 8⟩
private theorem refitP5_9_stats : triStatsFast 75 22 22 8 = (8775, 375615, 120405) := by decide +kernel
private theorem refitP5_9_rank_0 : triRankChunk 55 22 22 8 70 6 0 = 140589 := by decide +kernel
private theorem refitP5_9_rank_1 : triRankChunk 55 22 22 8 6 0 140589 = 143459 := by decide +kernel
private theorem refitP5_9_rank : triRankFastB 55 75 22 22 8 = 143459 := by
  apply triRankFastB_of_chunk
  rw [show 75 + 1 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, refitP5_9_rank_0]
  exact refitP5_9_rank_1
private def cML_refitP5_9_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_refitP5_9_v : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_refitP5_9_v : cFastB 22 22 8 97 22 22 = 135 := by decide +kernel
private theorem root_refitP5_9_v : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_refitP5_9_v : buildCMid 22 22 8 97 (nmin (75 + 1) 22) 0 = cML_refitP5_9_v := by decide +kernel
private theorem rl_refitP5_9_v : buildRInf 2 135 200 1 = rIL_refitP5_9_v := by decide +kernel
private theorem refitP5_9_v_0 : pluckerChunk 75 22 22 8 97 2 11 cML_refitP5_9_v rIL_refitP5_9_v 135 26 93 0 0 = (99443, 516356) := by decide +kernel
private theorem refitP5_9_v_1 : pluckerChunk 75 22 22 8 97 2 11 cML_refitP5_9_v rIL_refitP5_9_v 135 26 67 99443 516356 = (259501, 3443362) := by decide +kernel
private theorem refitP5_9_v_2 : pluckerChunk 75 22 22 8 97 2 11 cML_refitP5_9_v rIL_refitP5_9_v 135 26 41 259501 3443362 = (329050, 6392073) := by decide +kernel
private theorem refitP5_9_v_3 : pluckerChunk 75 22 22 8 97 2 11 cML_refitP5_9_v rIL_refitP5_9_v 135 26 15 329050 6392073 = (333726, 6682702) := by decide +kernel
private theorem refitP5_9_v_4 : pluckerChunk 75 22 22 8 97 2 11 cML_refitP5_9_v rIL_refitP5_9_v 135 15 0 333726 6682702 = (333726, 6682702) := by decide +kernel
private theorem refitP5_9_v : pluckerUGFast 75 22 22 8 97 2 = (333726, 6682702) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_9_v root_refitP5_9_v cm_refitP5_9_v rl_refitP5_9_v
  rw [show 22 + 97 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refitP5_9_v_0]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refitP5_9_v_1]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refitP5_9_v_2]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refitP5_9_v_3]
  exact refitP5_9_v_4
private def cML_refitP5_9_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_refitP5_9_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132]
private theorem cMF_refitP5_9_u : cFastB 22 22 8 97 22 22 = 135 := by decide +kernel
private theorem root_refitP5_9_u : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_refitP5_9_u : buildCMid 22 22 8 97 (nmin (75 + 1) 22) 0 = cML_refitP5_9_u := by decide +kernel
private theorem rl_refitP5_9_u : buildRInf 8 135 200 1 = rIL_refitP5_9_u := by decide +kernel
private theorem refitP5_9_u_0 : pluckerChunk 75 22 22 8 97 8 11 cML_refitP5_9_u rIL_refitP5_9_u 135 26 93 0 0 = (89514, 1017242) := by decide +kernel
private theorem refitP5_9_u_1 : pluckerChunk 75 22 22 8 97 8 11 cML_refitP5_9_u rIL_refitP5_9_u 135 26 67 89514 1017242 = (219760, 4476867) := by decide +kernel
private theorem refitP5_9_u_2 : pluckerChunk 75 22 22 8 97 8 11 cML_refitP5_9_u rIL_refitP5_9_u 135 26 41 219760 4476867 = (259661, 6461294) := by decide +kernel
private theorem refitP5_9_u_3 : pluckerChunk 75 22 22 8 97 8 11 cML_refitP5_9_u rIL_refitP5_9_u 135 26 15 259661 6461294 = (259739, 6466866) := by decide +kernel
private theorem refitP5_9_u_4 : pluckerChunk 75 22 22 8 97 8 11 cML_refitP5_9_u rIL_refitP5_9_u 135 15 0 259739 6466866 = (259739, 6466866) := by decide +kernel
private theorem refitP5_9_u : pluckerUGFast 75 22 22 8 97 8 = (259739, 6466866) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_9_u root_refitP5_9_u cm_refitP5_9_u rl_refitP5_9_u
  rw [show 22 + 97 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refitP5_9_u_0]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refitP5_9_u_1]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refitP5_9_u_2]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refitP5_9_u_3]
  exact refitP5_9_u_4
theorem refitP5_9_checked2601_2900 : proved 2601 2900 refitP5_9 := by
  change skewCheck 2601 2900 8500000 8 ⟨55,75,22,22,8,2,122⟩ = true
  exact skewCheck_of_vals refitP5_9_stats refitP5_9_rank refitP5_9_u refitP5_9_v (by decide +kernel)

def refitP5_10 : Device := ⟨⟨55,75,22,22,8,1,91⟩, 8500000, 8⟩
private theorem refitP5_10_stats : triStatsFast 75 22 22 8 = (8775, 375615, 120405) := by decide +kernel
private theorem refitP5_10_rank_0 : triRankChunk 55 22 22 8 70 6 0 = 140589 := by decide +kernel
private theorem refitP5_10_rank_1 : triRankChunk 55 22 22 8 6 0 140589 = 143459 := by decide +kernel
private theorem refitP5_10_rank : triRankFastB 55 75 22 22 8 = 143459 := by
  apply triRankFastB_of_chunk
  rw [show 75 + 1 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, refitP5_10_rank_0]
  exact refitP5_10_rank_1
private def cML_refitP5_10_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_refitP5_10_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_refitP5_10_v : cFastB 22 22 8 97 22 22 = 135 := by decide +kernel
private theorem root_refitP5_10_v : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_refitP5_10_v : buildCMid 22 22 8 97 (nmin (75 + 1) 22) 0 = cML_refitP5_10_v := by decide +kernel
private theorem rl_refitP5_10_v : buildRInf 1 135 200 1 = rIL_refitP5_10_v := by decide +kernel
private theorem refitP5_10_v_0 : pluckerChunk 75 22 22 8 97 1 11 cML_refitP5_10_v rIL_refitP5_10_v 135 26 93 0 0 = (101154, 417787) := by decide +kernel
private theorem refitP5_10_v_1 : pluckerChunk 75 22 22 8 97 1 11 cML_refitP5_10_v rIL_refitP5_10_v 135 26 67 101154 417787 = (268220, 3153739) := by decide +kernel
private theorem refitP5_10_v_2 : pluckerChunk 75 22 22 8 97 1 11 cML_refitP5_10_v rIL_refitP5_10_v 135 26 41 268220 3153739 = (345390, 6272238) := by decide +kernel
private theorem refitP5_10_v_3 : pluckerChunk 75 22 22 8 97 1 11 cML_refitP5_10_v rIL_refitP5_10_v 135 26 15 345390 6272238 = (352650, 6710333) := by decide +kernel
private theorem refitP5_10_v_4 : pluckerChunk 75 22 22 8 97 1 11 cML_refitP5_10_v rIL_refitP5_10_v 135 15 0 352650 6710333 = (352650, 6710333) := by decide +kernel
private theorem refitP5_10_v : pluckerUGFast 75 22 22 8 97 1 = (352650, 6710333) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_10_v root_refitP5_10_v cm_refitP5_10_v rl_refitP5_10_v
  rw [show 22 + 97 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refitP5_10_v_0]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refitP5_10_v_1]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refitP5_10_v_2]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refitP5_10_v_3]
  exact refitP5_10_v_4
private def cML_refitP5_10_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_refitP5_10_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132]
private theorem cMF_refitP5_10_u : cFastB 22 22 8 97 22 22 = 135 := by decide +kernel
private theorem root_refitP5_10_u : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_refitP5_10_u : buildCMid 22 22 8 97 (nmin (75 + 1) 22) 0 = cML_refitP5_10_u := by decide +kernel
private theorem rl_refitP5_10_u : buildRInf 8 135 200 1 = rIL_refitP5_10_u := by decide +kernel
private theorem refitP5_10_u_0 : pluckerChunk 75 22 22 8 97 8 11 cML_refitP5_10_u rIL_refitP5_10_u 135 26 93 0 0 = (89514, 1017242) := by decide +kernel
private theorem refitP5_10_u_1 : pluckerChunk 75 22 22 8 97 8 11 cML_refitP5_10_u rIL_refitP5_10_u 135 26 67 89514 1017242 = (219760, 4476867) := by decide +kernel
private theorem refitP5_10_u_2 : pluckerChunk 75 22 22 8 97 8 11 cML_refitP5_10_u rIL_refitP5_10_u 135 26 41 219760 4476867 = (259661, 6461294) := by decide +kernel
private theorem refitP5_10_u_3 : pluckerChunk 75 22 22 8 97 8 11 cML_refitP5_10_u rIL_refitP5_10_u 135 26 15 259661 6461294 = (259739, 6466866) := by decide +kernel
private theorem refitP5_10_u_4 : pluckerChunk 75 22 22 8 97 8 11 cML_refitP5_10_u rIL_refitP5_10_u 135 15 0 259739 6466866 = (259739, 6466866) := by decide +kernel
private theorem refitP5_10_u : pluckerUGFast 75 22 22 8 97 8 = (259739, 6466866) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_10_u root_refitP5_10_u cm_refitP5_10_u rl_refitP5_10_u
  rw [show 22 + 97 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refitP5_10_u_0]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refitP5_10_u_1]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refitP5_10_u_2]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refitP5_10_u_3]
  exact refitP5_10_u_4
theorem refitP5_10_checked2601_2900 : proved 2601 2900 refitP5_10 := by
  change skewCheck 2601 2900 8500000 8 ⟨55,75,22,22,8,1,91⟩ = true
  exact skewCheck_of_vals refitP5_10_stats refitP5_10_rank refitP5_10_u refitP5_10_v (by decide +kernel)

def refitP5_11 : Device := ⟨⟨51,70,20,20,7,2,140⟩, 25000, 6⟩
private theorem refitP5_11_stats : triStatsFast 70 20 20 7 = (6832, 272076, 84700) := by decide +kernel
private theorem refitP5_11_rank_0 : triRankChunk 51 20 20 7 70 1 0 = 103241 := by decide +kernel
private theorem refitP5_11_rank_1 : triRankChunk 51 20 20 7 1 0 103241 = 103292 := by decide +kernel
private theorem refitP5_11_rank : triRankFastB 51 70 20 20 7 = 103292 := by
  apply triRankFastB_of_chunk
  rw [show 70 + 1 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, refitP5_11_rank_0]
  exact refitP5_11_rank_1
private def cML_refitP5_11_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refitP5_11_v : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem cMF_refitP5_11_v : cFastB 20 20 7 90 20 20 = 112 := by decide +kernel
private theorem root_refitP5_11_v : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refitP5_11_v : buildCMid 20 20 7 90 (nmin (70 + 1) 20) 0 = cML_refitP5_11_v := by decide +kernel
private theorem rl_refitP5_11_v : buildRInf 2 112 200 1 = rIL_refitP5_11_v := by decide +kernel
private theorem refitP5_11_v_0 : pluckerChunk 70 20 20 7 90 2 10 cML_refitP5_11_v rIL_refitP5_11_v 112 26 84 0 0 = (84686, 469176) := by decide +kernel
private theorem refitP5_11_v_1 : pluckerChunk 70 20 20 7 90 2 10 cML_refitP5_11_v rIL_refitP5_11_v 112 26 58 84686 469176 = (199614, 2788161) := by decide +kernel
private theorem refitP5_11_v_2 : pluckerChunk 70 20 20 7 90 2 10 cML_refitP5_11_v rIL_refitP5_11_v 112 26 32 199614 2788161 = (239503, 4526989) := by decide +kernel
private theorem refitP5_11_v_3 : pluckerChunk 70 20 20 7 90 2 10 cML_refitP5_11_v rIL_refitP5_11_v 112 26 6 239503 4526989 = (240073, 4563012) := by decide +kernel
private theorem refitP5_11_v_4 : pluckerChunk 70 20 20 7 90 2 10 cML_refitP5_11_v rIL_refitP5_11_v 112 6 0 240073 4563012 = (240073, 4563012) := by decide +kernel
private theorem refitP5_11_v : pluckerUGFast 70 20 20 7 90 2 = (240073, 4563012) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_11_v root_refitP5_11_v cm_refitP5_11_v rl_refitP5_11_v
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, refitP5_11_v_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, refitP5_11_v_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, refitP5_11_v_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, refitP5_11_v_3]
  exact refitP5_11_v_4
private def cML_refitP5_11_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refitP5_11_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106]
private theorem cMF_refitP5_11_u : cFastB 20 20 7 90 20 20 = 112 := by decide +kernel
private theorem root_refitP5_11_u : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refitP5_11_u : buildCMid 20 20 7 90 (nmin (70 + 1) 20) 0 = cML_refitP5_11_u := by decide +kernel
private theorem rl_refitP5_11_u : buildRInf 6 112 200 1 = rIL_refitP5_11_u := by decide +kernel
private theorem refitP5_11_u_0 : pluckerChunk 70 20 20 7 90 6 10 cML_refitP5_11_u rIL_refitP5_11_u 112 26 84 0 0 = (78300, 768150) := by decide +kernel
private theorem refitP5_11_u_1 : pluckerChunk 70 20 20 7 90 6 10 cML_refitP5_11_u rIL_refitP5_11_u 112 26 58 78300 768150 = (175852, 3302864) := by decide +kernel
private theorem refitP5_11_u_2 : pluckerChunk 70 20 20 7 90 6 10 cML_refitP5_11_u rIL_refitP5_11_u 112 26 32 175852 3302864 = (199967, 4464415) := by decide +kernel
private theorem refitP5_11_u_3 : pluckerChunk 70 20 20 7 90 6 10 cML_refitP5_11_u rIL_refitP5_11_u 112 26 6 199967 4464415 = (199967, 4464415) := by decide +kernel
private theorem refitP5_11_u_4 : pluckerChunk 70 20 20 7 90 6 10 cML_refitP5_11_u rIL_refitP5_11_u 112 6 0 199967 4464415 = (199967, 4464415) := by decide +kernel
private theorem refitP5_11_u : pluckerUGFast 70 20 20 7 90 6 = (199967, 4464415) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_11_u root_refitP5_11_u cm_refitP5_11_u rl_refitP5_11_u
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, refitP5_11_u_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, refitP5_11_u_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, refitP5_11_u_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, refitP5_11_u_3]
  exact refitP5_11_u_4
theorem refitP5_11_checked2601_2900 : proved 2601 2900 refitP5_11 := by
  change skewCheck 2601 2900 25000 6 ⟨51,70,20,20,7,2,140⟩ = true
  exact skewCheck_of_vals refitP5_11_stats refitP5_11_rank refitP5_11_u refitP5_11_v (by decide +kernel)

def refitP5_12 : Device := ⟨⟨51,70,20,20,7,1,97⟩, 25000, 6⟩
private theorem refitP5_12_stats : triStatsFast 70 20 20 7 = (6832, 272076, 84700) := by decide +kernel
private theorem refitP5_12_rank_0 : triRankChunk 51 20 20 7 70 1 0 = 103241 := by decide +kernel
private theorem refitP5_12_rank_1 : triRankChunk 51 20 20 7 1 0 103241 = 103292 := by decide +kernel
private theorem refitP5_12_rank : triRankFastB 51 70 20 20 7 = 103292 := by
  apply triRankFastB_of_chunk
  rw [show 70 + 1 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, refitP5_12_rank_0]
  exact refitP5_12_rank_1
private def cML_refitP5_12_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refitP5_12_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_refitP5_12_v : cFastB 20 20 7 90 20 20 = 112 := by decide +kernel
private theorem root_refitP5_12_v : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refitP5_12_v : buildCMid 20 20 7 90 (nmin (70 + 1) 20) 0 = cML_refitP5_12_v := by decide +kernel
private theorem rl_refitP5_12_v : buildRInf 1 112 200 1 = rIL_refitP5_12_v := by decide +kernel
private theorem refitP5_12_v_0 : pluckerChunk 70 20 20 7 90 1 10 cML_refitP5_12_v rIL_refitP5_12_v 112 26 84 0 0 = (86359, 382039) := by decide +kernel
private theorem refitP5_12_v_1 : pluckerChunk 70 20 20 7 90 1 10 cML_refitP5_12_v rIL_refitP5_12_v 112 26 58 86359 382039 = (207186, 2584547) := by decide +kernel
private theorem refitP5_12_v_2 : pluckerChunk 70 20 20 7 90 1 10 cML_refitP5_12_v rIL_refitP5_12_v 112 26 32 207186 2584547 = (253022, 4501653) := by decide +kernel
private theorem refitP5_12_v_3 : pluckerChunk 70 20 20 7 90 1 10 cML_refitP5_12_v rIL_refitP5_12_v 112 26 6 253022 4501653 = (254367, 4583903) := by decide +kernel
private theorem refitP5_12_v_4 : pluckerChunk 70 20 20 7 90 1 10 cML_refitP5_12_v rIL_refitP5_12_v 112 6 0 254367 4583903 = (254367, 4583903) := by decide +kernel
private theorem refitP5_12_v : pluckerUGFast 70 20 20 7 90 1 = (254367, 4583903) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_12_v root_refitP5_12_v cm_refitP5_12_v rl_refitP5_12_v
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, refitP5_12_v_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, refitP5_12_v_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, refitP5_12_v_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, refitP5_12_v_3]
  exact refitP5_12_v_4
private def cML_refitP5_12_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refitP5_12_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106]
private theorem cMF_refitP5_12_u : cFastB 20 20 7 90 20 20 = 112 := by decide +kernel
private theorem root_refitP5_12_u : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refitP5_12_u : buildCMid 20 20 7 90 (nmin (70 + 1) 20) 0 = cML_refitP5_12_u := by decide +kernel
private theorem rl_refitP5_12_u : buildRInf 6 112 200 1 = rIL_refitP5_12_u := by decide +kernel
private theorem refitP5_12_u_0 : pluckerChunk 70 20 20 7 90 6 10 cML_refitP5_12_u rIL_refitP5_12_u 112 26 84 0 0 = (78300, 768150) := by decide +kernel
private theorem refitP5_12_u_1 : pluckerChunk 70 20 20 7 90 6 10 cML_refitP5_12_u rIL_refitP5_12_u 112 26 58 78300 768150 = (175852, 3302864) := by decide +kernel
private theorem refitP5_12_u_2 : pluckerChunk 70 20 20 7 90 6 10 cML_refitP5_12_u rIL_refitP5_12_u 112 26 32 175852 3302864 = (199967, 4464415) := by decide +kernel
private theorem refitP5_12_u_3 : pluckerChunk 70 20 20 7 90 6 10 cML_refitP5_12_u rIL_refitP5_12_u 112 26 6 199967 4464415 = (199967, 4464415) := by decide +kernel
private theorem refitP5_12_u_4 : pluckerChunk 70 20 20 7 90 6 10 cML_refitP5_12_u rIL_refitP5_12_u 112 6 0 199967 4464415 = (199967, 4464415) := by decide +kernel
private theorem refitP5_12_u : pluckerUGFast 70 20 20 7 90 6 = (199967, 4464415) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_12_u root_refitP5_12_u cm_refitP5_12_u rl_refitP5_12_u
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, refitP5_12_u_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, refitP5_12_u_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, refitP5_12_u_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, refitP5_12_u_3]
  exact refitP5_12_u_4
theorem refitP5_12_checked2601_2900 : proved 2601 2900 refitP5_12 := by
  change skewCheck 2601 2900 25000 6 ⟨51,70,20,20,7,1,97⟩ = true
  exact skewCheck_of_vals refitP5_12_stats refitP5_12_rank refitP5_12_u refitP5_12_v (by decide +kernel)

def refitP5_13 : Device := ⟨⟨65,89,26,26,11,5,104⟩, 25000, 8⟩
private theorem refitP5_13_stats : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel
private theorem refitP5_13_rank_0 : triRankChunk 65 26 26 11 70 20 0 = 211865 := by decide +kernel
private theorem refitP5_13_rank_1 : triRankChunk 65 26 26 11 20 0 211865 = 283355 := by decide +kernel
private theorem refitP5_13_rank : triRankFastB 65 89 26 26 11 = 283355 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, refitP5_13_rank_0]
  exact refitP5_13_rank_1
private def cML_refitP5_13_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_refitP5_13_v : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180]
private theorem cMF_refitP5_13_v : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_refitP5_13_v : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_refitP5_13_v : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_refitP5_13_v := by decide +kernel
private theorem rl_refitP5_13_v : buildRInf 5 192 200 1 = rIL_refitP5_13_v := by decide +kernel
private theorem refitP5_13_v_0 : pluckerChunk 89 26 26 11 115 5 13 cML_refitP5_13_v rIL_refitP5_13_v 192 26 115 0 0 = (125765, 988880) := by decide +kernel
private theorem refitP5_13_v_1 : pluckerChunk 89 26 26 11 115 5 13 cML_refitP5_13_v rIL_refitP5_13_v 192 26 89 125765 988880 = (410113, 6455223) := by decide +kernel
private theorem refitP5_13_v_2 : pluckerChunk 89 26 26 11 115 5 13 cML_refitP5_13_v rIL_refitP5_13_v 192 26 63 410113 6455223 = (565905, 13328895) := by decide +kernel
private theorem refitP5_13_v_3 : pluckerChunk 89 26 26 11 115 5 13 cML_refitP5_13_v rIL_refitP5_13_v 192 26 37 565905 13328895 = (600085, 15588519) := by decide +kernel
private theorem refitP5_13_v_4 : pluckerChunk 89 26 26 11 115 5 13 cML_refitP5_13_v rIL_refitP5_13_v 192 26 11 600085 15588519 = (600085, 15588519) := by decide +kernel
private theorem refitP5_13_v_5 : pluckerChunk 89 26 26 11 115 5 13 cML_refitP5_13_v rIL_refitP5_13_v 192 11 0 600085 15588519 = (600085, 15588519) := by decide +kernel
private theorem refitP5_13_v : pluckerUGFast 89 26 26 11 115 5 = (600085, 15588519) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_13_v root_refitP5_13_v cm_refitP5_13_v rl_refitP5_13_v
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, refitP5_13_v_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, refitP5_13_v_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, refitP5_13_v_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, refitP5_13_v_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, refitP5_13_v_4]
  exact refitP5_13_v_5
private def cML_refitP5_13_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_refitP5_13_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181]
private theorem cMF_refitP5_13_u : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_refitP5_13_u : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_refitP5_13_u : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_refitP5_13_u := by decide +kernel
private theorem rl_refitP5_13_u : buildRInf 8 192 200 1 = rIL_refitP5_13_u := by decide +kernel
private theorem refitP5_13_u_0 : pluckerChunk 89 26 26 11 115 8 13 cML_refitP5_13_u rIL_refitP5_13_u 192 26 115 0 0 = (120587, 1310126) := by decide +kernel
private theorem refitP5_13_u_1 : pluckerChunk 89 26 26 11 115 8 13 cML_refitP5_13_u rIL_refitP5_13_u 192 26 89 120587 1310126 = (385631, 7408593) := by decide +kernel
private theorem refitP5_13_u_2 : pluckerChunk 89 26 26 11 115 8 13 cML_refitP5_13_u rIL_refitP5_13_u 192 26 63 385631 7408593 = (521117, 13920059) := by decide +kernel
private theorem refitP5_13_u_3 : pluckerChunk 89 26 26 11 115 8 13 cML_refitP5_13_u rIL_refitP5_13_u 192 26 37 521117 13920059 = (542027, 15368357) := by decide +kernel
private theorem refitP5_13_u_4 : pluckerChunk 89 26 26 11 115 8 13 cML_refitP5_13_u rIL_refitP5_13_u 192 26 11 542027 15368357 = (542027, 15368357) := by decide +kernel
private theorem refitP5_13_u_5 : pluckerChunk 89 26 26 11 115 8 13 cML_refitP5_13_u rIL_refitP5_13_u 192 11 0 542027 15368357 = (542027, 15368357) := by decide +kernel
private theorem refitP5_13_u : pluckerUGFast 89 26 26 11 115 8 = (542027, 15368357) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_13_u root_refitP5_13_u cm_refitP5_13_u rl_refitP5_13_u
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, refitP5_13_u_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, refitP5_13_u_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, refitP5_13_u_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, refitP5_13_u_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, refitP5_13_u_4]
  exact refitP5_13_u_5
theorem refitP5_13_checked2601_2900 : proved 2601 2900 refitP5_13 := by
  change skewCheck 2601 2900 25000 8 ⟨65,89,26,26,11,5,104⟩ = true
  exact skewCheck_of_vals refitP5_13_stats refitP5_13_rank refitP5_13_u refitP5_13_v (by decide +kernel)

def refitP5_14 : Device := ⟨⟨77,106,28,28,11,13,317⟩, 8500000, 9⟩
private theorem refitP5_14_stats : triStatsFast 106 28 28 11 = (20088, 1201086, 356730) := by decide +kernel
private theorem refitP5_14_rank_0 : triRankChunk 77 28 28 11 70 37 0 = 197328 := by decide +kernel
private theorem refitP5_14_rank_1 : triRankChunk 77 28 28 11 37 0 197328 = 459858 := by decide +kernel
private theorem refitP5_14_rank : triRankFastB 77 106 28 28 11 = 459858 := by
  apply triRankFastB_of_chunk
  rw [show 106 + 1 = 70 + 37 by decide, triRankChunk_add, Nat.zero_add, refitP5_14_rank_0]
  exact refitP5_14_rank_1
private def cML_refitP5_14_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_refitP5_14_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211]
private theorem cMF_refitP5_14_v : cFastB 28 28 11 134 28 28 = 216 := by decide +kernel
private theorem root_refitP5_14_v : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_refitP5_14_v : buildCMid 28 28 11 134 (nmin (106 + 1) 28) 0 = cML_refitP5_14_v := by decide +kernel
private theorem rl_refitP5_14_v : buildRInf 13 216 200 1 = rIL_refitP5_14_v := by decide +kernel
private theorem refitP5_14_v_0 : pluckerChunk 106 28 28 11 134 13 14 cML_refitP5_14_v rIL_refitP5_14_v 216 26 136 0 0 = (141299, 2240817) := by decide +kernel
private theorem refitP5_14_v_1 : pluckerChunk 106 28 28 11 134 13 14 cML_refitP5_14_v rIL_refitP5_14_v 216 26 110 141299 2240817 = (505286, 12125789) := by decide +kernel
private theorem refitP5_14_v_2 : pluckerChunk 106 28 28 11 134 13 14 cML_refitP5_14_v rIL_refitP5_14_v 216 26 84 505286 12125789 = (726208, 23727405) := by decide +kernel
private theorem refitP5_14_v_3 : pluckerChunk 106 28 28 11 134 13 14 cML_refitP5_14_v rIL_refitP5_14_v 216 26 58 726208 23727405 = (802029, 29519797) := by decide +kernel
private theorem refitP5_14_v_4 : pluckerChunk 106 28 28 11 134 13 14 cML_refitP5_14_v rIL_refitP5_14_v 216 26 32 802029 29519797 = (802879, 29603184) := by decide +kernel
private theorem refitP5_14_v_5 : pluckerChunk 106 28 28 11 134 13 14 cML_refitP5_14_v rIL_refitP5_14_v 216 26 6 802879 29603184 = (802879, 29603184) := by decide +kernel
private theorem refitP5_14_v_6 : pluckerChunk 106 28 28 11 134 13 14 cML_refitP5_14_v rIL_refitP5_14_v 216 6 0 802879 29603184 = (802879, 29603184) := by decide +kernel
private theorem refitP5_14_v : pluckerUGFast 106 28 28 11 134 13 = (802879, 29603184) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_14_v root_refitP5_14_v cm_refitP5_14_v rl_refitP5_14_v
  rw [show 28 + 134 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, refitP5_14_v_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, refitP5_14_v_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, refitP5_14_v_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, refitP5_14_v_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, refitP5_14_v_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, refitP5_14_v_5]
  exact refitP5_14_v_6
private def cML_refitP5_14_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_refitP5_14_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207]
private theorem cMF_refitP5_14_u : cFastB 28 28 11 134 28 28 = 216 := by decide +kernel
private theorem root_refitP5_14_u : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_refitP5_14_u : buildCMid 28 28 11 134 (nmin (106 + 1) 28) 0 = cML_refitP5_14_u := by decide +kernel
private theorem rl_refitP5_14_u : buildRInf 9 216 200 1 = rIL_refitP5_14_u := by decide +kernel
private theorem refitP5_14_u_0 : pluckerChunk 106 28 28 11 134 9 14 cML_refitP5_14_u rIL_refitP5_14_u 216 26 136 0 0 = (148203, 1757257) := by decide +kernel
private theorem refitP5_14_u_1 : pluckerChunk 106 28 28 11 134 9 14 cML_refitP5_14_u rIL_refitP5_14_u 216 26 110 148203 1757257 = (536256, 10638879) := by decide +kernel
private theorem refitP5_14_u_2 : pluckerChunk 106 28 28 11 134 9 14 cML_refitP5_14_u rIL_refitP5_14_u 216 26 84 536256 10638879 = (781800, 22476237) := by decide +kernel
private theorem refitP5_14_u_3 : pluckerChunk 106 28 28 11 134 9 14 cML_refitP5_14_u rIL_refitP5_14_u 216 26 58 781800 22476237 = (881478, 29718296) := by decide +kernel
private theorem refitP5_14_u_4 : pluckerChunk 106 28 28 11 134 9 14 cML_refitP5_14_u rIL_refitP5_14_u 216 26 32 881478 29718296 = (885831, 30125008) := by decide +kernel
private theorem refitP5_14_u_5 : pluckerChunk 106 28 28 11 134 9 14 cML_refitP5_14_u rIL_refitP5_14_u 216 26 6 885831 30125008 = (885831, 30125008) := by decide +kernel
private theorem refitP5_14_u_6 : pluckerChunk 106 28 28 11 134 9 14 cML_refitP5_14_u rIL_refitP5_14_u 216 6 0 885831 30125008 = (885831, 30125008) := by decide +kernel
private theorem refitP5_14_u : pluckerUGFast 106 28 28 11 134 9 = (885831, 30125008) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_14_u root_refitP5_14_u cm_refitP5_14_u rl_refitP5_14_u
  rw [show 28 + 134 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, refitP5_14_u_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, refitP5_14_u_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, refitP5_14_u_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, refitP5_14_u_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, refitP5_14_u_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, refitP5_14_u_5]
  exact refitP5_14_u_6
theorem refitP5_14_checked2601_2900 : proved 2601 2900 refitP5_14 := by
  change skewCheck 2601 2900 8500000 9 ⟨77,106,28,28,11,13,317⟩ = true
  exact skewCheck_of_vals refitP5_14_stats refitP5_14_rank refitP5_14_u refitP5_14_v (by decide +kernel)


end Koala7039.Projection.Cases
