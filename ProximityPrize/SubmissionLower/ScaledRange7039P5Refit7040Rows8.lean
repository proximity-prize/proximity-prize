import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows7
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP5_50 : Device := ⟨⟨80,109,36,36,15,12,89⟩, 125, 0⟩
private theorem refitP5_50_stats : triStatsFast 109 36 36 15 = (32384, 2045560, 741584) := by decide +kernel
private theorem refitP5_50_rank_0 : triRankChunk 80 36 36 15 70 40 0 = 341390 := by decide +kernel
private theorem refitP5_50_rank_1 : triRankChunk 80 36 36 15 40 0 341390 = 751030 := by decide +kernel
private theorem refitP5_50_rank : triRankFastB 80 109 36 36 15 = 751030 := by
  apply triRankFastB_of_chunk
  rw [show 109 + 1 = 70 + 40 by decide, triRankChunk_add, Nat.zero_add, refitP5_50_rank_0]
  exact refitP5_50_rank_1
private def cML_refitP5_50_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_refitP5_50_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342]
private theorem cMF_refitP5_50_v : cFastB 36 36 15 145 36 36 = 352 := by decide +kernel
private theorem root_refitP5_50_v : Nat.sqrt 352 = 18 := by decide +kernel
private theorem cm_refitP5_50_v : buildCMid 36 36 15 145 (nmin (109 + 1) 36) 0 = cML_refitP5_50_v := by decide +kernel
private theorem rl_refitP5_50_v : buildRInf 12 352 200 1 = rIL_refitP5_50_v := by decide +kernel
private theorem refitP5_50_v_0 : pluckerChunk 109 36 36 15 145 12 18 cML_refitP5_50_v rIL_refitP5_50_v 352 26 155 0 0 = (148470, 2204250) := by decide +kernel
private theorem refitP5_50_v_1 : pluckerChunk 109 36 36 15 145 12 18 cML_refitP5_50_v rIL_refitP5_50_v 352 26 129 148470 2204250 = (737654, 14803766) := by decide +kernel
private theorem refitP5_50_v_2 : pluckerChunk 109 36 36 15 145 12 18 cML_refitP5_50_v rIL_refitP5_50_v 352 26 103 737654 14803766 = (1166914, 33784416) := by decide +kernel
private theorem refitP5_50_v_3 : pluckerChunk 109 36 36 15 145 12 18 cML_refitP5_50_v rIL_refitP5_50_v 352 26 77 1166914 33784416 = (1358372, 47019554) := by decide +kernel
private theorem refitP5_50_v_4 : pluckerChunk 109 36 36 15 145 12 18 cML_refitP5_50_v rIL_refitP5_50_v 352 26 51 1358372 47019554 = (1374673, 48499489) := by decide +kernel
private theorem refitP5_50_v_5 : pluckerChunk 109 36 36 15 145 12 18 cML_refitP5_50_v rIL_refitP5_50_v 352 26 25 1374673 48499489 = (1374673, 48499489) := by decide +kernel
private theorem refitP5_50_v_6 : pluckerChunk 109 36 36 15 145 12 18 cML_refitP5_50_v rIL_refitP5_50_v 352 25 0 1374673 48499489 = (1374673, 48499489) := by decide +kernel
private theorem refitP5_50_v : pluckerUGFast 109 36 36 15 145 12 = (1374673, 48499489) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_50_v root_refitP5_50_v cm_refitP5_50_v rl_refitP5_50_v
  rw [show 36 + 145 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, refitP5_50_v_0]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, refitP5_50_v_1]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, refitP5_50_v_2]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, refitP5_50_v_3]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, refitP5_50_v_4]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, refitP5_50_v_5]
  exact refitP5_50_v_6
private def cML_refitP5_50_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_refitP5_50_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342]
private theorem cMF_refitP5_50_u : cFastB 36 36 15 145 36 36 = 352 := by decide +kernel
private theorem root_refitP5_50_u : Nat.sqrt 352 = 18 := by decide +kernel
private theorem cm_refitP5_50_u : buildCMid 36 36 15 145 (nmin (109 + 1) 36) 0 = cML_refitP5_50_u := by decide +kernel
private theorem rl_refitP5_50_u : buildRInf 0 352 200 1 = rIL_refitP5_50_u := by decide +kernel
private theorem refitP5_50_u_0 : pluckerChunk 109 36 36 15 145 0 18 cML_refitP5_50_u rIL_refitP5_50_u 352 26 155 0 0 = (169218, 480990) := by decide +kernel
private theorem refitP5_50_u_1 : pluckerChunk 109 36 36 15 145 0 18 cML_refitP5_50_u rIL_refitP5_50_u 352 26 129 169218 480990 = (879018, 5508267) := by decide +kernel
private theorem refitP5_50_u_2 : pluckerChunk 109 36 36 15 145 0 18 cML_refitP5_50_u rIL_refitP5_50_u 352 26 103 879018 5508267 = (1497688, 20106740) := by decide +kernel
private theorem refitP5_50_u_3 : pluckerChunk 109 36 36 15 145 0 18 cML_refitP5_50_u rIL_refitP5_50_u 352 26 77 1497688 20106740 = (1882358, 38735870) := by decide +kernel
private theorem refitP5_50_u_4 : pluckerChunk 109 36 36 15 145 0 18 cML_refitP5_50_u rIL_refitP5_50_u 352 26 51 1882358 38735870 = (2033916, 49711214) := by decide +kernel
private theorem refitP5_50_u_5 : pluckerChunk 109 36 36 15 145 0 18 cML_refitP5_50_u rIL_refitP5_50_u 352 26 25 2033916 49711214 = (2044412, 50686985) := by decide +kernel
private theorem refitP5_50_u_6 : pluckerChunk 109 36 36 15 145 0 18 cML_refitP5_50_u rIL_refitP5_50_u 352 25 0 2044412 50686985 = (2044412, 50686985) := by decide +kernel
private theorem refitP5_50_u : pluckerUGFast 109 36 36 15 145 0 = (2044412, 50686985) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_50_u root_refitP5_50_u cm_refitP5_50_u rl_refitP5_50_u
  rw [show 36 + 145 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, refitP5_50_u_0]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, refitP5_50_u_1]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, refitP5_50_u_2]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, refitP5_50_u_3]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, refitP5_50_u_4]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, refitP5_50_u_5]
  exact refitP5_50_u_6
theorem refitP5_50_checked2601_2900 : proved 2601 2900 refitP5_50 := by
  change skewCheck 2601 2900 125 0 ⟨80,109,36,36,15,12,89⟩ = true
  exact skewCheck_of_vals refitP5_50_stats refitP5_50_rank refitP5_50_u refitP5_50_v (by decide +kernel)

def refitP5_51 : Device := ⟨⟨76,103,34,34,15,11,88⟩, 119, 0⟩
private theorem refitP5_51_stats : triStatsFast 103 34 34 15 = (27840, 1661680, 605480) := by decide +kernel
private theorem refitP5_51_rank_0 : triRankChunk 76 34 34 15 70 34 0 = 331934 := by decide +kernel
private theorem refitP5_51_rank_1 : triRankChunk 76 34 34 15 34 0 331934 = 618094 := by decide +kernel
private theorem refitP5_51_rank : triRankFastB 76 103 34 34 15 = 618094 := by
  apply triRankFastB_of_chunk
  rw [show 103 + 1 = 70 + 34 by decide, triRankChunk_add, Nat.zero_add, refitP5_51_rank_0]
  exact refitP5_51_rank_1
private def cML_refitP5_51_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_refitP5_51_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308]
private theorem cMF_refitP5_51_v : cFastB 34 34 15 137 34 34 = 320 := by decide +kernel
private theorem root_refitP5_51_v : Nat.sqrt 320 = 17 := by decide +kernel
private theorem cm_refitP5_51_v : buildCMid 34 34 15 137 (nmin (103 + 1) 34) 0 = cML_refitP5_51_v := by decide +kernel
private theorem rl_refitP5_51_v : buildRInf 11 320 200 1 = rIL_refitP5_51_v := by decide +kernel
private theorem refitP5_51_v_0 : pluckerChunk 103 34 34 15 137 11 17 cML_refitP5_51_v rIL_refitP5_51_v 320 26 145 0 0 = (139825, 1936360) := by decide +kernel
private theorem refitP5_51_v_1 : pluckerChunk 103 34 34 15 137 11 17 cML_refitP5_51_v rIL_refitP5_51_v 320 26 119 139825 1936360 = (651260, 12766188) := by decide +kernel
private theorem refitP5_51_v_2 : pluckerChunk 103 34 34 15 137 11 17 cML_refitP5_51_v rIL_refitP5_51_v 320 26 93 651260 12766188 = (994746, 28105694) := by decide +kernel
private theorem refitP5_51_v_3 : pluckerChunk 103 34 34 15 137 11 17 cML_refitP5_51_v rIL_refitP5_51_v 320 26 67 994746 28105694 = (1123208, 36963837) := by decide +kernel
private theorem refitP5_51_v_4 : pluckerChunk 103 34 34 15 137 11 17 cML_refitP5_51_v rIL_refitP5_51_v 320 26 41 1123208 36963837 = (1127368, 37340457) := by decide +kernel
private theorem refitP5_51_v_5 : pluckerChunk 103 34 34 15 137 11 17 cML_refitP5_51_v rIL_refitP5_51_v 320 26 15 1127368 37340457 = (1127368, 37340457) := by decide +kernel
private theorem refitP5_51_v_6 : pluckerChunk 103 34 34 15 137 11 17 cML_refitP5_51_v rIL_refitP5_51_v 320 15 0 1127368 37340457 = (1127368, 37340457) := by decide +kernel
private theorem refitP5_51_v : pluckerUGFast 103 34 34 15 137 11 = (1127368, 37340457) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_51_v root_refitP5_51_v cm_refitP5_51_v rl_refitP5_51_v
  rw [show 34 + 137 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, refitP5_51_v_0]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, refitP5_51_v_1]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refitP5_51_v_2]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refitP5_51_v_3]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refitP5_51_v_4]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refitP5_51_v_5]
  exact refitP5_51_v_6
private def cML_refitP5_51_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_refitP5_51_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306]
private theorem cMF_refitP5_51_u : cFastB 34 34 15 137 34 34 = 320 := by decide +kernel
private theorem root_refitP5_51_u : Nat.sqrt 320 = 17 := by decide +kernel
private theorem cm_refitP5_51_u : buildCMid 34 34 15 137 (nmin (103 + 1) 34) 0 = cML_refitP5_51_u := by decide +kernel
private theorem rl_refitP5_51_u : buildRInf 0 320 200 1 = rIL_refitP5_51_u := by decide +kernel
private theorem refitP5_51_u_0 : pluckerChunk 103 34 34 15 137 0 17 cML_refitP5_51_u rIL_refitP5_51_u 320 26 145 0 0 = (158844, 451800) := by decide +kernel
private theorem refitP5_51_u_1 : pluckerChunk 103 34 34 15 137 0 17 cML_refitP5_51_u rIL_refitP5_51_u 320 26 119 158844 451800 = (778834, 5106314) := by decide +kernel
private theorem refitP5_51_u_2 : pluckerChunk 103 34 34 15 137 0 17 cML_refitP5_51_u rIL_refitP5_51_u 320 26 93 778834 5106314 = (1283521, 17907155) := by decide +kernel
private theorem refitP5_51_u_3 : pluckerChunk 103 34 34 15 137 0 17 cML_refitP5_51_u rIL_refitP5_51_u 320 26 67 1283521 17907155 = (1573603, 32492661) := by decide +kernel
private theorem refitP5_51_u_4 : pluckerChunk 103 34 34 15 137 0 17 cML_refitP5_51_u rIL_refitP5_51_u 320 26 41 1573603 32492661 = (1660105, 38834693) := by decide +kernel
private theorem refitP5_51_u_5 : pluckerChunk 103 34 34 15 137 0 17 cML_refitP5_51_u rIL_refitP5_51_u 320 26 15 1660105 38834693 = (1661425, 38958901) := by decide +kernel
private theorem refitP5_51_u_6 : pluckerChunk 103 34 34 15 137 0 17 cML_refitP5_51_u rIL_refitP5_51_u 320 15 0 1661425 38958901 = (1661425, 38958901) := by decide +kernel
private theorem refitP5_51_u : pluckerUGFast 103 34 34 15 137 0 = (1661425, 38958901) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_51_u root_refitP5_51_u cm_refitP5_51_u rl_refitP5_51_u
  rw [show 34 + 137 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, refitP5_51_u_0]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, refitP5_51_u_1]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refitP5_51_u_2]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refitP5_51_u_3]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refitP5_51_u_4]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refitP5_51_u_5]
  exact refitP5_51_u_6
theorem refitP5_51_checked2601_2900 : proved 2601 2900 refitP5_51 := by
  change skewCheck 2601 2900 119 0 ⟨76,103,34,34,15,11,88⟩ = true
  exact skewCheck_of_vals refitP5_51_stats refitP5_51_rank refitP5_51_u refitP5_51_v (by decide +kernel)

def refitP5_52 : Device := ⟨⟨72,98,31,31,14,7,78⟩, 99, 0⟩
private theorem refitP5_52_stats : triStatsFast 98 31 31 14 = (22545, 1273275, 448195) := by decide +kernel
private theorem refitP5_52_rank_0 : triRankChunk 72 31 31 14 70 29 0 = 285723 := by decide +kernel
private theorem refitP5_52_rank_1 : triRankChunk 72 31 31 14 29 0 285723 = 475209 := by decide +kernel
private theorem refitP5_52_rank : triRankFastB 72 98 31 31 14 = 475209 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, refitP5_52_rank_0]
  exact refitP5_52_rank_1
private def cML_refitP5_52_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_refitP5_52_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258]
private theorem cMF_refitP5_52_v : cFastB 31 31 14 129 31 31 = 270 := by decide +kernel
private theorem root_refitP5_52_v : Nat.sqrt 270 = 16 := by decide +kernel
private theorem cm_refitP5_52_v : buildCMid 31 31 14 129 (nmin (98 + 1) 31) 0 = cML_refitP5_52_v := by decide +kernel
private theorem rl_refitP5_52_v : buildRInf 7 270 200 1 = rIL_refitP5_52_v := by decide +kernel
private theorem refitP5_52_v_0 : pluckerChunk 98 31 31 14 129 7 16 cML_refitP5_52_v rIL_refitP5_52_v 270 26 134 0 0 = (138096, 1360092) := by decide +kernel
private theorem refitP5_52_v_1 : pluckerChunk 98 31 31 14 129 7 16 cML_refitP5_52_v rIL_refitP5_52_v 270 26 108 138096 1360092 = (580082, 9402194) := by decide +kernel
private theorem refitP5_52_v_2 : pluckerChunk 98 31 31 14 129 7 16 cML_refitP5_52_v rIL_refitP5_52_v 270 26 82 580082 9402194 = (861038, 21271753) := by decide +kernel
private theorem refitP5_52_v_3 : pluckerChunk 98 31 31 14 129 7 16 cML_refitP5_52_v rIL_refitP5_52_v 270 26 56 861038 21271753 = (961224, 27901843) := by decide +kernel
private theorem refitP5_52_v_4 : pluckerChunk 98 31 31 14 129 7 16 cML_refitP5_52_v rIL_refitP5_52_v 270 26 30 961224 27901843 = (963844, 28130134) := by decide +kernel
private theorem refitP5_52_v_5 : pluckerChunk 98 31 31 14 129 7 16 cML_refitP5_52_v rIL_refitP5_52_v 270 26 4 963844 28130134 = (963844, 28130134) := by decide +kernel
private theorem refitP5_52_v_6 : pluckerChunk 98 31 31 14 129 7 16 cML_refitP5_52_v rIL_refitP5_52_v 270 4 0 963844 28130134 = (963844, 28130134) := by decide +kernel
private theorem refitP5_52_v : pluckerUGFast 98 31 31 14 129 7 = (963844, 28130134) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_52_v root_refitP5_52_v cm_refitP5_52_v rl_refitP5_52_v
  rw [show 31 + 129 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, refitP5_52_v_0]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, refitP5_52_v_1]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, refitP5_52_v_2]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, refitP5_52_v_3]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, refitP5_52_v_4]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, refitP5_52_v_5]
  exact refitP5_52_v_6
private def cML_refitP5_52_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_refitP5_52_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256]
private theorem cMF_refitP5_52_u : cFastB 31 31 14 129 31 31 = 270 := by decide +kernel
private theorem root_refitP5_52_u : Nat.sqrt 270 = 16 := by decide +kernel
private theorem cm_refitP5_52_u : buildCMid 31 31 14 129 (nmin (98 + 1) 31) 0 = cML_refitP5_52_u := by decide +kernel
private theorem rl_refitP5_52_u : buildRInf 0 270 200 1 = rIL_refitP5_52_u := by decide +kernel
private theorem refitP5_52_u_0 : pluckerChunk 98 31 31 14 129 0 16 cML_refitP5_52_u rIL_refitP5_52_u 270 26 134 0 0 = (150199, 427475) := by decide +kernel
private theorem refitP5_52_u_1 : pluckerChunk 98 31 31 14 129 0 16 cML_refitP5_52_u rIL_refitP5_52_u 270 26 108 150199 427475 = (660830, 4740319) := by decide +kernel
private theorem refitP5_52_u_2 : pluckerChunk 98 31 31 14 129 0 16 cML_refitP5_52_u rIL_refitP5_52_u 270 26 82 660830 4740319 = (1039069, 15506957) := by decide +kernel
private theorem refitP5_52_u_3 : pluckerChunk 98 31 31 14 129 0 16 cML_refitP5_52_u rIL_refitP5_52_u 270 26 56 1039069 15506957 = (1235129, 25958867) := by decide +kernel
private theorem refitP5_52_u_4 : pluckerChunk 98 31 31 14 129 0 16 cML_refitP5_52_u rIL_refitP5_52_u 270 26 30 1235129 25958867 = (1273193, 28809185) := by decide +kernel
private theorem refitP5_52_u_5 : pluckerChunk 98 31 31 14 129 0 16 cML_refitP5_52_u rIL_refitP5_52_u 270 26 4 1273193 28809185 = (1273193, 28809185) := by decide +kernel
private theorem refitP5_52_u_6 : pluckerChunk 98 31 31 14 129 0 16 cML_refitP5_52_u rIL_refitP5_52_u 270 4 0 1273193 28809185 = (1273193, 28809185) := by decide +kernel
private theorem refitP5_52_u : pluckerUGFast 98 31 31 14 129 0 = (1273193, 28809185) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_52_u root_refitP5_52_u cm_refitP5_52_u rl_refitP5_52_u
  rw [show 31 + 129 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, refitP5_52_u_0]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, refitP5_52_u_1]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, refitP5_52_u_2]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, refitP5_52_u_3]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, refitP5_52_u_4]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, refitP5_52_u_5]
  exact refitP5_52_u_6
theorem refitP5_52_checked2601_2900 : proved 2601 2900 refitP5_52 := by
  change skewCheck 2601 2900 99 0 ⟨72,98,31,31,14,7,78⟩ = true
  exact skewCheck_of_vals refitP5_52_stats refitP5_52_rank refitP5_52_u refitP5_52_v (by decide +kernel)

def refitP5_53 : Device := ⟨⟨55,75,23,23,10,4,62⟩, 129, 0⟩
private theorem refitP5_53_stats : triStatsFast 75 23 23 10 = (9933, 427581, 145662) := by decide +kernel
private theorem refitP5_53_rank_0 : triRankChunk 55 23 23 10 70 6 0 = 158155 := by decide +kernel
private theorem refitP5_53_rank_1 : triRankChunk 55 23 23 10 6 0 158155 = 161025 := by decide +kernel
private theorem refitP5_53_rank : triRankFastB 55 75 23 23 10 = 161025 := by
  apply triRankFastB_of_chunk
  rw [show 75 + 1 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, refitP5_53_rank_0]
  exact refitP5_53_rank_1
private def cML_refitP5_53_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_refitP5_53_v : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152]
private theorem cMF_refitP5_53_v : cFastB 23 23 10 98 23 23 = 154 := by decide +kernel
private theorem root_refitP5_53_v : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_refitP5_53_v : buildCMid 23 23 10 98 (nmin (75 + 1) 23) 0 = cML_refitP5_53_v := by decide +kernel
private theorem rl_refitP5_53_v : buildRInf 4 154 200 1 = rIL_refitP5_53_v := by decide +kernel
private theorem refitP5_53_v_0 : pluckerChunk 75 23 23 10 98 4 12 cML_refitP5_53_v rIL_refitP5_53_v 154 26 95 0 0 = (100829, 707967) := by decide +kernel
private theorem refitP5_53_v_1 : pluckerChunk 75 23 23 10 98 4 12 cML_refitP5_53_v rIL_refitP5_53_v 154 26 69 100829 707967 = (273265, 4199203) := by decide +kernel
private theorem refitP5_53_v_2 : pluckerChunk 75 23 23 10 98 4 12 cML_refitP5_53_v rIL_refitP5_53_v 154 26 43 273265 4199203 = (342158, 7246498) := by decide +kernel
private theorem refitP5_53_v_3 : pluckerChunk 75 23 23 10 98 4 12 cML_refitP5_53_v rIL_refitP5_53_v 154 26 17 342158 7246498 = (344950, 7425262) := by decide +kernel
private theorem refitP5_53_v_4 : pluckerChunk 75 23 23 10 98 4 12 cML_refitP5_53_v rIL_refitP5_53_v 154 17 0 344950 7425262 = (344950, 7425262) := by decide +kernel
private theorem refitP5_53_v : pluckerUGFast 75 23 23 10 98 4 = (344950, 7425262) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_53_v root_refitP5_53_v cm_refitP5_53_v rl_refitP5_53_v
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, refitP5_53_v_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, refitP5_53_v_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, refitP5_53_v_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, refitP5_53_v_3]
  exact refitP5_53_v_4
private def cML_refitP5_53_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_refitP5_53_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144]
private theorem cMF_refitP5_53_u : cFastB 23 23 10 98 23 23 = 154 := by decide +kernel
private theorem root_refitP5_53_u : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_refitP5_53_u : buildCMid 23 23 10 98 (nmin (75 + 1) 23) 0 = cML_refitP5_53_u := by decide +kernel
private theorem rl_refitP5_53_u : buildRInf 0 154 200 1 = rIL_refitP5_53_u := by decide +kernel
private theorem refitP5_53_u_0 : pluckerChunk 75 23 23 10 98 0 12 cML_refitP5_53_u rIL_refitP5_53_u 154 26 95 0 0 = (107731, 315280) := by decide +kernel
private theorem refitP5_53_u_1 : pluckerChunk 75 23 23 10 98 0 12 cML_refitP5_53_u rIL_refitP5_53_u 154 26 69 107731 315280 = (310392, 2960116) := by decide +kernel
private theorem refitP5_53_u_2 : pluckerChunk 75 23 23 10 98 0 12 cML_refitP5_53_u rIL_refitP5_53_u 154 26 43 310392 2960116 = (412758, 6704337) := by decide +kernel
private theorem refitP5_53_u_3 : pluckerChunk 75 23 23 10 98 0 12 cML_refitP5_53_u rIL_refitP5_53_u 154 26 17 412758 6704337 = (427518, 7546789) := by decide +kernel
private theorem refitP5_53_u_4 : pluckerChunk 75 23 23 10 98 0 12 cML_refitP5_53_u rIL_refitP5_53_u 154 17 0 427518 7546789 = (427518, 7546789) := by decide +kernel
private theorem refitP5_53_u : pluckerUGFast 75 23 23 10 98 0 = (427518, 7546789) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_53_u root_refitP5_53_u cm_refitP5_53_u rl_refitP5_53_u
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, refitP5_53_u_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, refitP5_53_u_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, refitP5_53_u_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, refitP5_53_u_3]
  exact refitP5_53_u_4
theorem refitP5_53_checked2601_2900 : proved 2601 2900 refitP5_53 := by
  change skewCheck 2601 2900 129 0 ⟨55,75,23,23,10,4,62⟩ = true
  exact skewCheck_of_vals refitP5_53_stats refitP5_53_rank refitP5_53_u refitP5_53_v (by decide +kernel)

def refitP5_54 : Device := ⟨⟨44,60,18,18,7,2,70⟩, 130, 0⟩
private theorem refitP5_54_stats : triStatsFast 60 18 18 7 = (4992, 171400, 56384) := by decide +kernel
private theorem refitP5_54_rank_0 : triRankChunk 44 18 18 7 61 0 0 = 65271 := by decide +kernel
private theorem refitP5_54_rank : triRankFastB 44 60 18 18 7 = 65271 := by
  apply triRankFastB_of_chunk
  exact refitP5_54_rank_0
private def cML_refitP5_54_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_refitP5_54_v : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91]
private theorem cMF_refitP5_54_v : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_refitP5_54_v : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_refitP5_54_v : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_refitP5_54_v := by decide +kernel
private theorem rl_refitP5_54_v : buildRInf 2 96 200 1 = rIL_refitP5_54_v := by decide +kernel
private theorem refitP5_54_v_0 : pluckerChunk 60 18 18 7 78 2 9 cML_refitP5_54_v rIL_refitP5_54_v 96 26 70 0 0 = (65167, 383609) := by decide +kernel
private theorem refitP5_54_v_1 : pluckerChunk 60 18 18 7 78 2 9 cML_refitP5_54_v rIL_refitP5_54_v 96 26 44 65167 383609 = (136482, 1916218) := by decide +kernel
private theorem refitP5_54_v_2 : pluckerChunk 60 18 18 7 78 2 9 cML_refitP5_54_v rIL_refitP5_54_v 96 26 18 136482 1916218 = (148893, 2441401) := by decide +kernel
private theorem refitP5_54_v_3 : pluckerChunk 60 18 18 7 78 2 9 cML_refitP5_54_v rIL_refitP5_54_v 96 18 0 148893 2441401 = (148893, 2441401) := by decide +kernel
private theorem refitP5_54_v : pluckerUGFast 60 18 18 7 78 2 = (148893, 2441401) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_54_v root_refitP5_54_v cm_refitP5_54_v rl_refitP5_54_v
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, refitP5_54_v_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, refitP5_54_v_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, refitP5_54_v_2]
  exact refitP5_54_v_3
private def cML_refitP5_54_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_refitP5_54_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_refitP5_54_u : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_refitP5_54_u : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_refitP5_54_u : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_refitP5_54_u := by decide +kernel
private theorem rl_refitP5_54_u : buildRInf 0 96 200 1 = rIL_refitP5_54_u := by decide +kernel
private theorem refitP5_54_u_0 : pluckerChunk 60 18 18 7 78 0 9 cML_refitP5_54_u rIL_refitP5_54_u 96 26 70 0 0 = (68546, 239389) := by decide +kernel
private theorem refitP5_54_u_1 : pluckerChunk 60 18 18 7 78 0 9 cML_refitP5_54_u rIL_refitP5_54_u 96 26 44 68546 239389 = (150859, 1666510) := by decide +kernel
private theorem refitP5_54_u_2 : pluckerChunk 60 18 18 7 78 0 9 cML_refitP5_54_u rIL_refitP5_54_u 96 26 18 150859 1666510 = (171250, 2463168) := by decide +kernel
private theorem refitP5_54_u_3 : pluckerChunk 60 18 18 7 78 0 9 cML_refitP5_54_u rIL_refitP5_54_u 96 18 0 171250 2463168 = (171250, 2463168) := by decide +kernel
private theorem refitP5_54_u : pluckerUGFast 60 18 18 7 78 0 = (171250, 2463168) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_54_u root_refitP5_54_u cm_refitP5_54_u rl_refitP5_54_u
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, refitP5_54_u_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, refitP5_54_u_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, refitP5_54_u_2]
  exact refitP5_54_u_3
theorem refitP5_54_checked2601_2900 : proved 2601 2900 refitP5_54 := by
  change skewCheck 2601 2900 130 0 ⟨44,60,18,18,7,2,70⟩ = true
  exact skewCheck_of_vals refitP5_54_stats refitP5_54_rank refitP5_54_u refitP5_54_v (by decide +kernel)

def refitP5_55 : Device := ⟨⟨55,75,23,23,10,11,187⟩, 129, 0⟩
private theorem refitP5_55_stats : triStatsFast 75 23 23 10 = (9933, 427581, 145662) := by decide +kernel
private theorem refitP5_55_rank_0 : triRankChunk 55 23 23 10 70 6 0 = 158155 := by decide +kernel
private theorem refitP5_55_rank_1 : triRankChunk 55 23 23 10 6 0 158155 = 161025 := by decide +kernel
private theorem refitP5_55_rank : triRankFastB 55 75 23 23 10 = 161025 := by
  apply triRankFastB_of_chunk
  rw [show 75 + 1 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, refitP5_55_rank_0]
  exact refitP5_55_rank_1
private def cML_refitP5_55_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_refitP5_55_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144]
private theorem cMF_refitP5_55_v : cFastB 23 23 10 98 23 23 = 154 := by decide +kernel
private theorem root_refitP5_55_v : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_refitP5_55_v : buildCMid 23 23 10 98 (nmin (75 + 1) 23) 0 = cML_refitP5_55_v := by decide +kernel
private theorem rl_refitP5_55_v : buildRInf 11 154 200 1 = rIL_refitP5_55_v := by decide +kernel
private theorem refitP5_55_v_0 : pluckerChunk 75 23 23 10 98 11 12 cML_refitP5_55_v rIL_refitP5_55_v 154 26 95 0 0 = (88909, 1253761) := by decide +kernel
private theorem refitP5_55_v_1 : pluckerChunk 75 23 23 10 98 11 12 cML_refitP5_55_v rIL_refitP5_55_v 154 26 69 88909 1253761 = (227333, 5199794) := by decide +kernel
private theorem refitP5_55_v_2 : pluckerChunk 75 23 23 10 98 11 12 cML_refitP5_55_v rIL_refitP5_55_v 154 26 43 227333 5199794 = (264053, 7075845) := by decide +kernel
private theorem refitP5_55_v_3 : pluckerChunk 75 23 23 10 98 11 12 cML_refitP5_55_v rIL_refitP5_55_v 154 26 17 264053 7075845 = (264053, 7075845) := by decide +kernel
private theorem refitP5_55_v_4 : pluckerChunk 75 23 23 10 98 11 12 cML_refitP5_55_v rIL_refitP5_55_v 154 17 0 264053 7075845 = (264053, 7075845) := by decide +kernel
private theorem refitP5_55_v : pluckerUGFast 75 23 23 10 98 11 = (264053, 7075845) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_55_v root_refitP5_55_v cm_refitP5_55_v rl_refitP5_55_v
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, refitP5_55_v_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, refitP5_55_v_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, refitP5_55_v_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, refitP5_55_v_3]
  exact refitP5_55_v_4
private def cML_refitP5_55_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_refitP5_55_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144]
private theorem cMF_refitP5_55_u : cFastB 23 23 10 98 23 23 = 154 := by decide +kernel
private theorem root_refitP5_55_u : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_refitP5_55_u : buildCMid 23 23 10 98 (nmin (75 + 1) 23) 0 = cML_refitP5_55_u := by decide +kernel
private theorem rl_refitP5_55_u : buildRInf 0 154 200 1 = rIL_refitP5_55_u := by decide +kernel
private theorem refitP5_55_u_0 : pluckerChunk 75 23 23 10 98 0 12 cML_refitP5_55_u rIL_refitP5_55_u 154 26 95 0 0 = (107731, 315280) := by decide +kernel
private theorem refitP5_55_u_1 : pluckerChunk 75 23 23 10 98 0 12 cML_refitP5_55_u rIL_refitP5_55_u 154 26 69 107731 315280 = (310392, 2960116) := by decide +kernel
private theorem refitP5_55_u_2 : pluckerChunk 75 23 23 10 98 0 12 cML_refitP5_55_u rIL_refitP5_55_u 154 26 43 310392 2960116 = (412758, 6704337) := by decide +kernel
private theorem refitP5_55_u_3 : pluckerChunk 75 23 23 10 98 0 12 cML_refitP5_55_u rIL_refitP5_55_u 154 26 17 412758 6704337 = (427518, 7546789) := by decide +kernel
private theorem refitP5_55_u_4 : pluckerChunk 75 23 23 10 98 0 12 cML_refitP5_55_u rIL_refitP5_55_u 154 17 0 427518 7546789 = (427518, 7546789) := by decide +kernel
private theorem refitP5_55_u : pluckerUGFast 75 23 23 10 98 0 = (427518, 7546789) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_55_u root_refitP5_55_u cm_refitP5_55_u rl_refitP5_55_u
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, refitP5_55_u_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, refitP5_55_u_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, refitP5_55_u_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, refitP5_55_u_3]
  exact refitP5_55_u_4
theorem refitP5_55_checked2601_2900 : proved 2601 2900 refitP5_55 := by
  change skewCheck 2601 2900 129 0 ⟨55,75,23,23,10,11,187⟩ = true
  exact skewCheck_of_vals refitP5_55_stats refitP5_55_rank refitP5_55_u refitP5_55_v (by decide +kernel)

def refitP5_56 : Device := ⟨⟨44,60,18,18,7,6,364⟩, 130, 0⟩
private theorem refitP5_56_stats : triStatsFast 60 18 18 7 = (4992, 171400, 56384) := by decide +kernel
private theorem refitP5_56_rank_0 : triRankChunk 44 18 18 7 61 0 0 = 65271 := by decide +kernel
private theorem refitP5_56_rank : triRankFastB 44 60 18 18 7 = 65271 := by
  apply triRankFastB_of_chunk
  exact refitP5_56_rank_0
private def cML_refitP5_56_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_refitP5_56_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem cMF_refitP5_56_v : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_refitP5_56_v : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_refitP5_56_v : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_refitP5_56_v := by decide +kernel
private theorem rl_refitP5_56_v : buildRInf 6 96 200 1 = rIL_refitP5_56_v := by decide +kernel
private theorem refitP5_56_v_0 : pluckerChunk 60 18 18 7 78 6 9 cML_refitP5_56_v rIL_refitP5_56_v 96 26 70 0 0 = (58969, 607819) := by decide +kernel
private theorem refitP5_56_v_1 : pluckerChunk 60 18 18 7 78 6 9 cML_refitP5_56_v rIL_refitP5_56_v 96 26 44 58969 607819 = (115805, 2139089) := by decide +kernel
private theorem refitP5_56_v_2 : pluckerChunk 60 18 18 7 78 6 9 cML_refitP5_56_v rIL_refitP5_56_v 96 26 18 115805 2139089 = (120790, 2372201) := by decide +kernel
private theorem refitP5_56_v_3 : pluckerChunk 60 18 18 7 78 6 9 cML_refitP5_56_v rIL_refitP5_56_v 96 18 0 120790 2372201 = (120790, 2372201) := by decide +kernel
private theorem refitP5_56_v : pluckerUGFast 60 18 18 7 78 6 = (120790, 2372201) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_56_v root_refitP5_56_v cm_refitP5_56_v rl_refitP5_56_v
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, refitP5_56_v_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, refitP5_56_v_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, refitP5_56_v_2]
  exact refitP5_56_v_3
private def cML_refitP5_56_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_refitP5_56_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_refitP5_56_u : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_refitP5_56_u : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_refitP5_56_u : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_refitP5_56_u := by decide +kernel
private theorem rl_refitP5_56_u : buildRInf 0 96 200 1 = rIL_refitP5_56_u := by decide +kernel
private theorem refitP5_56_u_0 : pluckerChunk 60 18 18 7 78 0 9 cML_refitP5_56_u rIL_refitP5_56_u 96 26 70 0 0 = (68546, 239389) := by decide +kernel
private theorem refitP5_56_u_1 : pluckerChunk 60 18 18 7 78 0 9 cML_refitP5_56_u rIL_refitP5_56_u 96 26 44 68546 239389 = (150859, 1666510) := by decide +kernel
private theorem refitP5_56_u_2 : pluckerChunk 60 18 18 7 78 0 9 cML_refitP5_56_u rIL_refitP5_56_u 96 26 18 150859 1666510 = (171250, 2463168) := by decide +kernel
private theorem refitP5_56_u_3 : pluckerChunk 60 18 18 7 78 0 9 cML_refitP5_56_u rIL_refitP5_56_u 96 18 0 171250 2463168 = (171250, 2463168) := by decide +kernel
private theorem refitP5_56_u : pluckerUGFast 60 18 18 7 78 0 = (171250, 2463168) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_56_u root_refitP5_56_u cm_refitP5_56_u rl_refitP5_56_u
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, refitP5_56_u_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, refitP5_56_u_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, refitP5_56_u_2]
  exact refitP5_56_u_3
theorem refitP5_56_checked2601_2900 : proved 2601 2900 refitP5_56 := by
  change skewCheck 2601 2900 130 0 ⟨44,60,18,18,7,6,364⟩ = true
  exact skewCheck_of_vals refitP5_56_stats refitP5_56_rank refitP5_56_u refitP5_56_v (by decide +kernel)


end Koala7039.Projection.Cases
