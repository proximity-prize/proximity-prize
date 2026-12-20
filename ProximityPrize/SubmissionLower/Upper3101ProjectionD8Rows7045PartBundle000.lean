import ProximityPrize.SubmissionLower.Device7039

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper3101ProjectionD8Device1 : Device := ⟨⟨96,132,36,36,15,21,351⟩, 25000000, 15⟩
private theorem upper3101ProjectionD8Device1_count : triStatsFast 132 36 36 15 = (40480, 3025176, 932392) := by decide +kernel
private theorem upper3101ProjectionD8Device1_rank_0 : triRankChunk 96 36 36 15 70 63 0 = 250284 := by decide +kernel
private theorem upper3101ProjectionD8Device1_rank_1 : triRankChunk 96 36 36 15 63 0 250284 = 1148152 := by decide +kernel
private theorem upper3101ProjectionD8Device1_rank : triRankFastB 96 132 36 36 15 = 1148152 := by
  apply triRankFastB_of_chunk
  rw [show 132 + 1 = 70 + 63 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD8Device1_rank_0]
  exact upper3101ProjectionD8Device1_rank_1
private def cML_upper3101ProjectionD8Device1_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_upper3101ProjectionD8Device1_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331]
private theorem cMF_upper3101ProjectionD8Device1_right : cFastB 36 36 15 168 36 36 = 352 := by decide +kernel
private theorem root_upper3101ProjectionD8Device1_right : Nat.sqrt 352 = 18 := by decide +kernel
private theorem cm_upper3101ProjectionD8Device1_right : buildCMid 36 36 15 168 (nmin (132 + 1) 36) 0 = cML_upper3101ProjectionD8Device1_right := by decide +kernel
private theorem rl_upper3101ProjectionD8Device1_right : buildRInf 21 352 200 1 = rIL_upper3101ProjectionD8Device1_right := by decide +kernel
private theorem upper3101ProjectionD8Device1_right_0 : pluckerChunk 132 36 36 15 168 21 18 cML_upper3101ProjectionD8Device1_right rIL_upper3101ProjectionD8Device1_right 352 26 178 0 0 = (172676, 4116916) := by decide +kernel
private theorem upper3101ProjectionD8Device1_right_1 : pluckerChunk 132 36 36 15 168 21 18 cML_upper3101ProjectionD8Device1_right rIL_upper3101ProjectionD8Device1_right 352 26 152 172676 4116916 = (875662, 25677118) := by decide +kernel
private theorem upper3101ProjectionD8Device1_right_2 : pluckerChunk 132 36 36 15 168 21 18 cML_upper3101ProjectionD8Device1_right rIL_upper3101ProjectionD8Device1_right 352 26 126 875662 25677118 = (1428786, 55503200) := by decide +kernel
private theorem upper3101ProjectionD8Device1_right_3 : pluckerChunk 132 36 36 15 168 21 18 cML_upper3101ProjectionD8Device1_right rIL_upper3101ProjectionD8Device1_right 352 26 100 1428786 55503200 = (1743958, 80540498) := by decide +kernel
private theorem upper3101ProjectionD8Device1_right_4 : pluckerChunk 132 36 36 15 168 21 18 cML_upper3101ProjectionD8Device1_right rIL_upper3101ProjectionD8Device1_right 352 26 74 1743958 80540498 = (1829323, 89324321) := by decide +kernel
private theorem upper3101ProjectionD8Device1_right_5 : pluckerChunk 132 36 36 15 168 21 18 cML_upper3101ProjectionD8Device1_right rIL_upper3101ProjectionD8Device1_right 352 26 48 1829323 89324321 = (1829417, 89336347) := by decide +kernel
private theorem upper3101ProjectionD8Device1_right_6 : pluckerChunk 132 36 36 15 168 21 18 cML_upper3101ProjectionD8Device1_right rIL_upper3101ProjectionD8Device1_right 352 26 22 1829417 89336347 = (1829417, 89336347) := by decide +kernel
private theorem upper3101ProjectionD8Device1_right_7 : pluckerChunk 132 36 36 15 168 21 18 cML_upper3101ProjectionD8Device1_right rIL_upper3101ProjectionD8Device1_right 352 22 0 1829417 89336347 = (1829417, 89336347) := by decide +kernel
private theorem upper3101ProjectionD8Device1_right : pluckerUGFast 132 36 36 15 168 21 = (1829417, 89336347) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD8Device1_right root_upper3101ProjectionD8Device1_right cm_upper3101ProjectionD8Device1_right rl_upper3101ProjectionD8Device1_right
  rw [show 36 + 168 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device1_right_0]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device1_right_1]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device1_right_2]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device1_right_3]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device1_right_4]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device1_right_5]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device1_right_6]
  exact upper3101ProjectionD8Device1_right_7
private def cML_upper3101ProjectionD8Device1_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_upper3101ProjectionD8Device1_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342]
private theorem cMF_upper3101ProjectionD8Device1_left : cFastB 36 36 15 168 36 36 = 352 := by decide +kernel
private theorem root_upper3101ProjectionD8Device1_left : Nat.sqrt 352 = 18 := by decide +kernel
private theorem cm_upper3101ProjectionD8Device1_left : buildCMid 36 36 15 168 (nmin (132 + 1) 36) 0 = cML_upper3101ProjectionD8Device1_left := by decide +kernel
private theorem rl_upper3101ProjectionD8Device1_left : buildRInf 15 352 200 1 = rIL_upper3101ProjectionD8Device1_left := by decide +kernel
private theorem upper3101ProjectionD8Device1_left_0 : pluckerChunk 132 36 36 15 168 15 18 cML_upper3101ProjectionD8Device1_left rIL_upper3101ProjectionD8Device1_left 352 26 178 0 0 = (183050, 3265660) := by decide +kernel
private theorem upper3101ProjectionD8Device1_left_1 : pluckerChunk 132 36 36 15 168 15 18 cML_upper3101ProjectionD8Device1_left rIL_upper3101ProjectionD8Device1_left 352 26 152 183050 3265660 = (936348, 21803333) := by decide +kernel
private theorem upper3101ProjectionD8Device1_left_2 : pluckerChunk 132 36 36 15 168 15 18 cML_upper3101ProjectionD8Device1_left rIL_upper3101ProjectionD8Device1_left 352 26 126 936348 21803333 = (1545554, 50949307) := by decide +kernel
private theorem upper3101ProjectionD8Device1_left_3 : pluckerChunk 132 36 36 15 168 15 18 cML_upper3101ProjectionD8Device1_left rIL_upper3101ProjectionD8Device1_left 352 26 100 1545554 50949307 = (1916808, 78222761) := by decide +kernel
private theorem upper3101ProjectionD8Device1_left_4 : pluckerChunk 132 36 36 15 168 15 18 cML_upper3101ProjectionD8Device1_left rIL_upper3101ProjectionD8Device1_left 352 26 74 1916808 78222761 = (2051895, 91438309) := by decide +kernel
private theorem upper3101ProjectionD8Device1_left_5 : pluckerChunk 132 36 36 15 168 15 18 cML_upper3101ProjectionD8Device1_left rIL_upper3101ProjectionD8Device1_left 352 26 48 2051895 91438309 = (2055384, 91857180) := by decide +kernel
private theorem upper3101ProjectionD8Device1_left_6 : pluckerChunk 132 36 36 15 168 15 18 cML_upper3101ProjectionD8Device1_left rIL_upper3101ProjectionD8Device1_left 352 26 22 2055384 91857180 = (2055384, 91857180) := by decide +kernel
private theorem upper3101ProjectionD8Device1_left_7 : pluckerChunk 132 36 36 15 168 15 18 cML_upper3101ProjectionD8Device1_left rIL_upper3101ProjectionD8Device1_left 352 22 0 2055384 91857180 = (2055384, 91857180) := by decide +kernel
private theorem upper3101ProjectionD8Device1_left : pluckerUGFast 132 36 36 15 168 15 = (2055384, 91857180) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD8Device1_left root_upper3101ProjectionD8Device1_left cm_upper3101ProjectionD8Device1_left rl_upper3101ProjectionD8Device1_left
  rw [show 36 + 168 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device1_left_0]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device1_left_1]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device1_left_2]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device1_left_3]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device1_left_4]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device1_left_5]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device1_left_6]
  exact upper3101ProjectionD8Device1_left_7
theorem upper3101ProjectionD8Device1_ok : proved 3101 3200 upper3101ProjectionD8Device1 := by
  change skewCheck 3101 3200 25000000 15 ⟨96,132,36,36,15,21,351⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD8Device1_count upper3101ProjectionD8Device1_rank upper3101ProjectionD8Device1_left upper3101ProjectionD8Device1_right (by decide +kernel)

def upper3101ProjectionD8Device2 : Device := ⟨⟨66,90,26,26,10,4,99⟩, 8500000, 10⟩
private theorem upper3101ProjectionD8Device2_count : triStatsFast 90 26 26 10 = (14586, 748000, 239030) := by decide +kernel
private theorem upper3101ProjectionD8Device2_rank_0 : triRankChunk 66 26 26 10 70 21 0 = 207250 := by decide +kernel
private theorem upper3101ProjectionD8Device2_rank_1 : triRankChunk 66 26 26 10 21 0 207250 = 286021 := by decide +kernel
private theorem upper3101ProjectionD8Device2_rank : triRankFastB 66 90 26 26 10 = 286021 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD8Device2_rank_0]
  exact upper3101ProjectionD8Device2_rank_1
private def cML_upper3101ProjectionD8Device2_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_upper3101ProjectionD8Device2_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_upper3101ProjectionD8Device2_right : cFastB 26 26 10 116 26 26 = 187 := by decide +kernel
private theorem root_upper3101ProjectionD8Device2_right : Nat.sqrt 187 = 13 := by decide +kernel
private theorem cm_upper3101ProjectionD8Device2_right : buildCMid 26 26 10 116 (nmin (90 + 1) 26) 0 = cML_upper3101ProjectionD8Device2_right := by decide +kernel
private theorem rl_upper3101ProjectionD8Device2_right : buildRInf 4 187 200 1 = rIL_upper3101ProjectionD8Device2_right := by decide +kernel
private theorem upper3101ProjectionD8Device2_right_0 : pluckerChunk 90 26 26 10 116 4 13 cML_upper3101ProjectionD8Device2_right rIL_upper3101ProjectionD8Device2_right 187 26 116 0 0 = (128439, 885540) := by decide +kernel
private theorem upper3101ProjectionD8Device2_right_1 : pluckerChunk 90 26 26 10 116 4 13 cML_upper3101ProjectionD8Device2_right rIL_upper3101ProjectionD8Device2_right 187 26 90 128439 885540 = (416412, 6074776) := by decide +kernel
private theorem upper3101ProjectionD8Device2_right_2 : pluckerChunk 90 26 26 10 116 4 13 cML_upper3101ProjectionD8Device2_right rIL_upper3101ProjectionD8Device2_right 187 26 64 416412 6074776 = (579835, 13071623) := by decide +kernel
private theorem upper3101ProjectionD8Device2_right_3 : pluckerChunk 90 26 26 10 116 4 13 cML_upper3101ProjectionD8Device2_right rIL_upper3101ProjectionD8Device2_right 187 26 38 579835 13071623 = (622042, 15830470) := by decide +kernel
private theorem upper3101ProjectionD8Device2_right_4 : pluckerChunk 90 26 26 10 116 4 13 cML_upper3101ProjectionD8Device2_right rIL_upper3101ProjectionD8Device2_right 187 26 12 622042 15830470 = (622077, 15833527) := by decide +kernel
private theorem upper3101ProjectionD8Device2_right_5 : pluckerChunk 90 26 26 10 116 4 13 cML_upper3101ProjectionD8Device2_right rIL_upper3101ProjectionD8Device2_right 187 12 0 622077 15833527 = (622077, 15833527) := by decide +kernel
private theorem upper3101ProjectionD8Device2_right : pluckerUGFast 90 26 26 10 116 4 = (622077, 15833527) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD8Device2_right root_upper3101ProjectionD8Device2_right cm_upper3101ProjectionD8Device2_right rl_upper3101ProjectionD8Device2_right
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device2_right_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device2_right_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device2_right_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device2_right_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device2_right_4]
  exact upper3101ProjectionD8Device2_right_5
private def cML_upper3101ProjectionD8Device2_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_upper3101ProjectionD8Device2_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177]
private theorem cMF_upper3101ProjectionD8Device2_left : cFastB 26 26 10 116 26 26 = 187 := by decide +kernel
private theorem root_upper3101ProjectionD8Device2_left : Nat.sqrt 187 = 13 := by decide +kernel
private theorem cm_upper3101ProjectionD8Device2_left : buildCMid 26 26 10 116 (nmin (90 + 1) 26) 0 = cML_upper3101ProjectionD8Device2_left := by decide +kernel
private theorem rl_upper3101ProjectionD8Device2_left : buildRInf 10 187 200 1 = rIL_upper3101ProjectionD8Device2_left := by decide +kernel
private theorem upper3101ProjectionD8Device2_left_0 : pluckerChunk 90 26 26 10 116 10 13 cML_upper3101ProjectionD8Device2_left rIL_upper3101ProjectionD8Device2_left 187 26 116 0 0 = (118143, 1523796) := by decide +kernel
private theorem upper3101ProjectionD8Device2_left_1 : pluckerChunk 90 26 26 10 116 10 13 cML_upper3101ProjectionD8Device2_left rIL_upper3101ProjectionD8Device2_left 187 26 90 118143 1523796 = (369351, 7911401) := by decide +kernel
private theorem upper3101ProjectionD8Device2_left_2 : pluckerChunk 90 26 26 10 116 10 13 cML_upper3101ProjectionD8Device2_left rIL_upper3101ProjectionD8Device2_left 187 26 64 369351 7911401 = (494190, 14214932) := by decide +kernel
private theorem upper3101ProjectionD8Device2_left_3 : pluckerChunk 90 26 26 10 116 10 13 cML_upper3101ProjectionD8Device2_left rIL_upper3101ProjectionD8Device2_left 187 26 38 494190 14214932 = (510626, 15390362) := by decide +kernel
private theorem upper3101ProjectionD8Device2_left_4 : pluckerChunk 90 26 26 10 116 10 13 cML_upper3101ProjectionD8Device2_left rIL_upper3101ProjectionD8Device2_left 187 26 12 510626 15390362 = (510626, 15390362) := by decide +kernel
private theorem upper3101ProjectionD8Device2_left_5 : pluckerChunk 90 26 26 10 116 10 13 cML_upper3101ProjectionD8Device2_left rIL_upper3101ProjectionD8Device2_left 187 12 0 510626 15390362 = (510626, 15390362) := by decide +kernel
private theorem upper3101ProjectionD8Device2_left : pluckerUGFast 90 26 26 10 116 10 = (510626, 15390362) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD8Device2_left root_upper3101ProjectionD8Device2_left cm_upper3101ProjectionD8Device2_left rl_upper3101ProjectionD8Device2_left
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device2_left_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device2_left_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device2_left_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device2_left_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device2_left_4]
  exact upper3101ProjectionD8Device2_left_5
theorem upper3101ProjectionD8Device2_ok : proved 3101 3200 upper3101ProjectionD8Device2 := by
  change skewCheck 3101 3200 8500000 10 ⟨66,90,26,26,10,4,99⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD8Device2_count upper3101ProjectionD8Device2_rank upper3101ProjectionD8Device2_left upper3101ProjectionD8Device2_right (by decide +kernel)

def upper3101ProjectionD8Device3 : Device := ⟨⟨51,70,19,19,7,1,88⟩, 8500000, 7⟩
private theorem upper3101ProjectionD8Device3_count : triStatsFast 70 19 19 7 = (6396, 253240, 75980) := by decide +kernel
private theorem upper3101ProjectionD8Device3_rank_0 : triRankChunk 51 19 19 7 70 1 0 = 97425 := by decide +kernel
private theorem upper3101ProjectionD8Device3_rank_1 : triRankChunk 51 19 19 7 1 0 97425 = 97476 := by decide +kernel
private theorem upper3101ProjectionD8Device3_rank : triRankFastB 51 70 19 19 7 = 97476 := by
  apply triRankFastB_of_chunk
  rw [show 70 + 1 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD8Device3_rank_0]
  exact upper3101ProjectionD8Device3_rank_1
private def cML_upper3101ProjectionD8Device3_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_upper3101ProjectionD8Device3_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem cMF_upper3101ProjectionD8Device3_right : cFastB 19 19 7 89 19 19 = 104 := by decide +kernel
private theorem root_upper3101ProjectionD8Device3_right : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_upper3101ProjectionD8Device3_right : buildCMid 19 19 7 89 (nmin (70 + 1) 19) 0 = cML_upper3101ProjectionD8Device3_right := by decide +kernel
private theorem rl_upper3101ProjectionD8Device3_right : buildRInf 1 104 200 1 = rIL_upper3101ProjectionD8Device3_right := by decide +kernel
private theorem upper3101ProjectionD8Device3_right_0 : pluckerChunk 70 19 19 7 89 1 10 cML_upper3101ProjectionD8Device3_right rIL_upper3101ProjectionD8Device3_right 104 26 82 0 0 = (83743, 381177) := by decide +kernel
private theorem upper3101ProjectionD8Device3_right_1 : pluckerChunk 70 19 19 7 89 1 10 cML_upper3101ProjectionD8Device3_right rIL_upper3101ProjectionD8Device3_right 104 26 56 83743 381177 = (194770, 2502304) := by decide +kernel
private theorem upper3101ProjectionD8Device3_right_2 : pluckerChunk 70 19 19 7 89 1 10 cML_upper3101ProjectionD8Device3_right rIL_upper3101ProjectionD8Device3_right 104 26 30 194770 2502304 = (236004, 4263018) := by decide +kernel
private theorem upper3101ProjectionD8Device3_right_3 : pluckerChunk 70 19 19 7 89 1 10 cML_upper3101ProjectionD8Device3_right rIL_upper3101ProjectionD8Device3_right 104 26 4 236004 4263018 = (237016, 4325654) := by decide +kernel
private theorem upper3101ProjectionD8Device3_right_4 : pluckerChunk 70 19 19 7 89 1 10 cML_upper3101ProjectionD8Device3_right rIL_upper3101ProjectionD8Device3_right 104 4 0 237016 4325654 = (237016, 4325654) := by decide +kernel
private theorem upper3101ProjectionD8Device3_right : pluckerUGFast 70 19 19 7 89 1 = (237016, 4325654) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD8Device3_right root_upper3101ProjectionD8Device3_right cm_upper3101ProjectionD8Device3_right rl_upper3101ProjectionD8Device3_right
  rw [show 19 + 89 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device3_right_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device3_right_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device3_right_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device3_right_3]
  exact upper3101ProjectionD8Device3_right_4
private def cML_upper3101ProjectionD8Device3_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_upper3101ProjectionD8Device3_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98]
private theorem cMF_upper3101ProjectionD8Device3_left : cFastB 19 19 7 89 19 19 = 104 := by decide +kernel
private theorem root_upper3101ProjectionD8Device3_left : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_upper3101ProjectionD8Device3_left : buildCMid 19 19 7 89 (nmin (70 + 1) 19) 0 = cML_upper3101ProjectionD8Device3_left := by decide +kernel
private theorem rl_upper3101ProjectionD8Device3_left : buildRInf 7 104 200 1 = rIL_upper3101ProjectionD8Device3_left := by decide +kernel
private theorem upper3101ProjectionD8Device3_left_0 : pluckerChunk 70 19 19 7 89 7 10 cML_upper3101ProjectionD8Device3_left rIL_upper3101ProjectionD8Device3_left 104 26 82 0 0 = (74252, 823838) := by decide +kernel
private theorem upper3101ProjectionD8Device3_left_1 : pluckerChunk 70 19 19 7 89 7 10 cML_upper3101ProjectionD8Device3_left rIL_upper3101ProjectionD8Device3_left 104 26 56 74252 823838 = (160754, 3238484) := by decide +kernel
private theorem upper3101ProjectionD8Device3_left_2 : pluckerChunk 70 19 19 7 89 7 10 cML_upper3101ProjectionD8Device3_left rIL_upper3101ProjectionD8Device3_left 104 26 30 160754 3238484 = (179952, 4191747) := by decide +kernel
private theorem upper3101ProjectionD8Device3_left_3 : pluckerChunk 70 19 19 7 89 7 10 cML_upper3101ProjectionD8Device3_left rIL_upper3101ProjectionD8Device3_left 104 26 4 179952 4191747 = (179952, 4191747) := by decide +kernel
private theorem upper3101ProjectionD8Device3_left_4 : pluckerChunk 70 19 19 7 89 7 10 cML_upper3101ProjectionD8Device3_left rIL_upper3101ProjectionD8Device3_left 104 4 0 179952 4191747 = (179952, 4191747) := by decide +kernel
private theorem upper3101ProjectionD8Device3_left : pluckerUGFast 70 19 19 7 89 7 = (179952, 4191747) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD8Device3_left root_upper3101ProjectionD8Device3_left cm_upper3101ProjectionD8Device3_left rl_upper3101ProjectionD8Device3_left
  rw [show 19 + 89 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device3_left_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device3_left_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device3_left_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device3_left_3]
  exact upper3101ProjectionD8Device3_left_4
theorem upper3101ProjectionD8Device3_ok : proved 3101 3200 upper3101ProjectionD8Device3 := by
  change skewCheck 3101 3200 8500000 7 ⟨51,70,19,19,7,1,88⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD8Device3_count upper3101ProjectionD8Device3_rank upper3101ProjectionD8Device3_left upper3101ProjectionD8Device3_right (by decide +kernel)

def upper3101ProjectionD8Device4 : Device := ⟨⟨73,100,31,31,13,4,50⟩, 199, 1⟩
private theorem upper3101ProjectionD8Device4_count : triStatsFast 100 31 31 13 = (22743, 1307257, 449141) := by decide +kernel
private theorem upper3101ProjectionD8Device4_rank_0 : triRankChunk 73 31 31 13 70 31 0 = 270253 := by decide +kernel
private theorem upper3101ProjectionD8Device4_rank_1 : triRankChunk 73 31 31 13 31 0 270253 = 483585 := by decide +kernel
private theorem upper3101ProjectionD8Device4_rank : triRankFastB 73 100 31 31 13 = 483585 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD8Device4_rank_0]
  exact upper3101ProjectionD8Device4_rank_1
private def cML_upper3101ProjectionD8Device4_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_upper3101ProjectionD8Device4_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259]
private theorem cMF_upper3101ProjectionD8Device4_right : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_upper3101ProjectionD8Device4_right : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_upper3101ProjectionD8Device4_right : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_upper3101ProjectionD8Device4_right := by decide +kernel
private theorem rl_upper3101ProjectionD8Device4_right : buildRInf 4 266 200 1 = rIL_upper3101ProjectionD8Device4_right := by decide +kernel
private theorem upper3101ProjectionD8Device4_right_0 : pluckerChunk 100 31 31 13 131 4 16 cML_upper3101ProjectionD8Device4_right rIL_upper3101ProjectionD8Device4_right 266 26 136 0 0 = (146741, 1004709) := by decide +kernel
private theorem upper3101ProjectionD8Device4_right_1 : pluckerChunk 100 31 31 13 131 4 16 cML_upper3101ProjectionD8Device4_right rIL_upper3101ProjectionD8Device4_right 266 26 110 146741 1004709 = (622331, 7872265) := by decide +kernel
private theorem upper3101ProjectionD8Device4_right_2 : pluckerChunk 100 31 31 13 131 4 16 cML_upper3101ProjectionD8Device4_right rIL_upper3101ProjectionD8Device4_right 266 26 84 622331 7872265 = (945303, 20027694) := by decide +kernel
private theorem upper3101ProjectionD8Device4_right_3 : pluckerChunk 100 31 31 13 131 4 16 cML_upper3101ProjectionD8Device4_right rIL_upper3101ProjectionD8Device4_right 266 26 58 945303 20027694 = (1088710, 28947299) := by decide +kernel
private theorem upper3101ProjectionD8Device4_right_4 : pluckerChunk 100 31 31 13 131 4 16 cML_upper3101ProjectionD8Device4_right rIL_upper3101ProjectionD8Device4_right 266 26 32 1088710 28947299 = (1101937, 30043547) := by decide +kernel
private theorem upper3101ProjectionD8Device4_right_5 : pluckerChunk 100 31 31 13 131 4 16 cML_upper3101ProjectionD8Device4_right rIL_upper3101ProjectionD8Device4_right 266 26 6 1101937 30043547 = (1101937, 30043547) := by decide +kernel
private theorem upper3101ProjectionD8Device4_right_6 : pluckerChunk 100 31 31 13 131 4 16 cML_upper3101ProjectionD8Device4_right rIL_upper3101ProjectionD8Device4_right 266 6 0 1101937 30043547 = (1101937, 30043547) := by decide +kernel
private theorem upper3101ProjectionD8Device4_right : pluckerUGFast 100 31 31 13 131 4 = (1101937, 30043547) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD8Device4_right root_upper3101ProjectionD8Device4_right cm_upper3101ProjectionD8Device4_right rl_upper3101ProjectionD8Device4_right
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device4_right_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device4_right_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device4_right_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device4_right_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device4_right_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device4_right_5]
  exact upper3101ProjectionD8Device4_right_6
private def cML_upper3101ProjectionD8Device4_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_upper3101ProjectionD8Device4_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem cMF_upper3101ProjectionD8Device4_left : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_upper3101ProjectionD8Device4_left : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_upper3101ProjectionD8Device4_left : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_upper3101ProjectionD8Device4_left := by decide +kernel
private theorem rl_upper3101ProjectionD8Device4_left : buildRInf 1 266 200 1 = rIL_upper3101ProjectionD8Device4_left := by decide +kernel
private theorem upper3101ProjectionD8Device4_left_0 : pluckerChunk 100 31 31 13 131 1 16 cML_upper3101ProjectionD8Device4_left rIL_upper3101ProjectionD8Device4_left 266 26 136 0 0 = (151928, 584268) := by decide +kernel
private theorem upper3101ProjectionD8Device4_left_1 : pluckerChunk 100 31 31 13 131 1 16 cML_upper3101ProjectionD8Device4_left rIL_upper3101ProjectionD8Device4_left 266 26 110 151928 584268 = (657779, 5688208) := by decide +kernel
private theorem upper3101ProjectionD8Device4_left_2 : pluckerChunk 100 31 31 13 131 1 16 cML_upper3101ProjectionD8Device4_left rIL_upper3101ProjectionD8Device4_left 266 26 84 657779 5688208 = (1024930, 17168485) := by decide +kernel
private theorem upper3101ProjectionD8Device4_left_3 : pluckerChunk 100 31 31 13 131 1 16 cML_upper3101ProjectionD8Device4_left rIL_upper3101ProjectionD8Device4_left 266 26 58 1024930 17168485 = (1212398, 27693502) := by decide +kernel
private theorem upper3101ProjectionD8Device4_left_4 : pluckerChunk 100 31 31 13 131 1 16 cML_upper3101ProjectionD8Device4_left rIL_upper3101ProjectionD8Device4_left 266 26 32 1212398 27693502 = (1246234, 30319254) := by decide +kernel
private theorem upper3101ProjectionD8Device4_left_5 : pluckerChunk 100 31 31 13 131 1 16 cML_upper3101ProjectionD8Device4_left rIL_upper3101ProjectionD8Device4_left 266 26 6 1246234 30319254 = (1246234, 30319254) := by decide +kernel
private theorem upper3101ProjectionD8Device4_left_6 : pluckerChunk 100 31 31 13 131 1 16 cML_upper3101ProjectionD8Device4_left rIL_upper3101ProjectionD8Device4_left 266 6 0 1246234 30319254 = (1246234, 30319254) := by decide +kernel
private theorem upper3101ProjectionD8Device4_left : pluckerUGFast 100 31 31 13 131 1 = (1246234, 30319254) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD8Device4_left root_upper3101ProjectionD8Device4_left cm_upper3101ProjectionD8Device4_left rl_upper3101ProjectionD8Device4_left
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device4_left_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device4_left_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device4_left_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device4_left_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device4_left_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device4_left_5]
  exact upper3101ProjectionD8Device4_left_6
theorem upper3101ProjectionD8Device4_ok : proved 3101 3200 upper3101ProjectionD8Device4 := by
  change skewCheck 3101 3200 199 1 ⟨73,100,31,31,13,4,50⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD8Device4_count upper3101ProjectionD8Device4_rank upper3101ProjectionD8Device4_left upper3101ProjectionD8Device4_right (by decide +kernel)

def upper3101ProjectionD8Device5 : Device := ⟨⟨41,56,17,17,7,2,64⟩, 99, 0⟩
private theorem upper3101ProjectionD8Device5_count : triStatsFast 56 17 17 7 = (4268, 136972, 45800) := by decide +kernel
private theorem upper3101ProjectionD8Device5_rank_0 : triRankChunk 41 17 17 7 57 0 0 = 51847 := by decide +kernel
private theorem upper3101ProjectionD8Device5_rank : triRankFastB 41 56 17 17 7 = 51847 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD8Device5_rank_0
private def cML_upper3101ProjectionD8Device5_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_upper3101ProjectionD8Device5_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem cMF_upper3101ProjectionD8Device5_right : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem root_upper3101ProjectionD8Device5_right : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_upper3101ProjectionD8Device5_right : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_upper3101ProjectionD8Device5_right := by decide +kernel
private theorem rl_upper3101ProjectionD8Device5_right : buildRInf 2 88 200 1 = rIL_upper3101ProjectionD8Device5_right := by decide +kernel
private theorem upper3101ProjectionD8Device5_right_0 : pluckerChunk 56 17 17 7 73 2 9 cML_upper3101ProjectionD8Device5_right rIL_upper3101ProjectionD8Device5_right 88 26 64 0 0 = (56939, 348230) := by decide +kernel
private theorem upper3101ProjectionD8Device5_right_1 : pluckerChunk 56 17 17 7 73 2 9 cML_upper3101ProjectionD8Device5_right rIL_upper3101ProjectionD8Device5_right 88 26 38 56939 348230 = (112028, 1566035) := by decide +kernel
private theorem upper3101ProjectionD8Device5_right_2 : pluckerChunk 56 17 17 7 73 2 9 cML_upper3101ProjectionD8Device5_right rIL_upper3101ProjectionD8Device5_right 88 26 12 112028 1566035 = (118050, 1818643) := by decide +kernel
private theorem upper3101ProjectionD8Device5_right_3 : pluckerChunk 56 17 17 7 73 2 9 cML_upper3101ProjectionD8Device5_right rIL_upper3101ProjectionD8Device5_right 88 12 0 118050 1818643 = (118050, 1818643) := by decide +kernel
private theorem upper3101ProjectionD8Device5_right : pluckerUGFast 56 17 17 7 73 2 = (118050, 1818643) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD8Device5_right root_upper3101ProjectionD8Device5_right cm_upper3101ProjectionD8Device5_right rl_upper3101ProjectionD8Device5_right
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device5_right_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device5_right_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device5_right_2]
  exact upper3101ProjectionD8Device5_right_3
private def cML_upper3101ProjectionD8Device5_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_upper3101ProjectionD8Device5_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_upper3101ProjectionD8Device5_left : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem root_upper3101ProjectionD8Device5_left : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_upper3101ProjectionD8Device5_left : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_upper3101ProjectionD8Device5_left := by decide +kernel
private theorem rl_upper3101ProjectionD8Device5_left : buildRInf 0 88 200 1 = rIL_upper3101ProjectionD8Device5_left := by decide +kernel
private theorem upper3101ProjectionD8Device5_left_0 : pluckerChunk 56 17 17 7 73 0 9 cML_upper3101ProjectionD8Device5_left rIL_upper3101ProjectionD8Device5_left 88 26 64 0 0 = (60306, 219151) := by decide +kernel
private theorem upper3101ProjectionD8Device5_left_1 : pluckerChunk 56 17 17 7 73 0 9 cML_upper3101ProjectionD8Device5_left rIL_upper3101ProjectionD8Device5_left 88 26 38 60306 219151 = (125462, 1393350) := by decide +kernel
private theorem upper3101ProjectionD8Device5_left_2 : pluckerChunk 56 17 17 7 73 0 9 cML_upper3101ProjectionD8Device5_left rIL_upper3101ProjectionD8Device5_left 88 26 12 125462 1393350 = (136925, 1836410) := by decide +kernel
private theorem upper3101ProjectionD8Device5_left_3 : pluckerChunk 56 17 17 7 73 0 9 cML_upper3101ProjectionD8Device5_left rIL_upper3101ProjectionD8Device5_left 88 12 0 136925 1836410 = (136925, 1836410) := by decide +kernel
private theorem upper3101ProjectionD8Device5_left : pluckerUGFast 56 17 17 7 73 0 = (136925, 1836410) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD8Device5_left root_upper3101ProjectionD8Device5_left cm_upper3101ProjectionD8Device5_left rl_upper3101ProjectionD8Device5_left
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device5_left_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device5_left_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device5_left_2]
  exact upper3101ProjectionD8Device5_left_3
theorem upper3101ProjectionD8Device5_ok : proved 3101 3200 upper3101ProjectionD8Device5 := by
  change skewCheck 3101 3200 99 0 ⟨41,56,17,17,7,2,64⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD8Device5_count upper3101ProjectionD8Device5_rank upper3101ProjectionD8Device5_left upper3101ProjectionD8Device5_right (by decide +kernel)

def upper3101ProjectionD8Device6 : Device := ⟨⟨33,45,13,13,6,1,93⟩, 99, 0⟩
private theorem upper3101ProjectionD8Device6_count : triStatsFast 45 13 13 6 = (2212, 56700, 18284) := by decide +kernel
private theorem upper3101ProjectionD8Device6_rank_0 : triRankChunk 33 13 13 6 46 0 0 = 21952 := by decide +kernel
private theorem upper3101ProjectionD8Device6_rank : triRankFastB 33 45 13 13 6 = 21952 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD8Device6_rank_0
private def cML_upper3101ProjectionD8Device6_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 41, 46, 50, 53, 55]
private def rIL_upper3101ProjectionD8Device6_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem cMF_upper3101ProjectionD8Device6_right : cFastB 13 13 6 58 13 13 = 56 := by decide +kernel
private theorem root_upper3101ProjectionD8Device6_right : Nat.sqrt 56 = 7 := by decide +kernel
private theorem cm_upper3101ProjectionD8Device6_right : buildCMid 13 13 6 58 (nmin (45 + 1) 13) 0 = cML_upper3101ProjectionD8Device6_right := by decide +kernel
private theorem rl_upper3101ProjectionD8Device6_right : buildRInf 1 56 200 1 = rIL_upper3101ProjectionD8Device6_right := by decide +kernel
private theorem upper3101ProjectionD8Device6_right_0 : pluckerChunk 45 13 13 6 58 1 7 cML_upper3101ProjectionD8Device6_right rIL_upper3101ProjectionD8Device6_right 56 26 45 0 0 = (32852, 199961) := by decide +kernel
private theorem upper3101ProjectionD8Device6_right_1 : pluckerChunk 45 13 13 6 58 1 7 cML_upper3101ProjectionD8Device6_right rIL_upper3101ProjectionD8Device6_right 56 26 19 32852 199961 = (51524, 619795) := by decide +kernel
private theorem upper3101ProjectionD8Device6_right_2 : pluckerChunk 45 13 13 6 58 1 7 cML_upper3101ProjectionD8Device6_right rIL_upper3101ProjectionD8Device6_right 56 19 0 51524 619795 = (51623, 623879) := by decide +kernel
private theorem upper3101ProjectionD8Device6_right : pluckerUGFast 45 13 13 6 58 1 = (51623, 623879) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD8Device6_right root_upper3101ProjectionD8Device6_right cm_upper3101ProjectionD8Device6_right rl_upper3101ProjectionD8Device6_right
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device6_right_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device6_right_1]
  exact upper3101ProjectionD8Device6_right_2
private def cML_upper3101ProjectionD8Device6_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 41, 46, 50, 53, 55]
private def rIL_upper3101ProjectionD8Device6_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_upper3101ProjectionD8Device6_left : cFastB 13 13 6 58 13 13 = 56 := by decide +kernel
private theorem root_upper3101ProjectionD8Device6_left : Nat.sqrt 56 = 7 := by decide +kernel
private theorem cm_upper3101ProjectionD8Device6_left : buildCMid 13 13 6 58 (nmin (45 + 1) 13) 0 = cML_upper3101ProjectionD8Device6_left := by decide +kernel
private theorem rl_upper3101ProjectionD8Device6_left : buildRInf 0 56 200 1 = rIL_upper3101ProjectionD8Device6_left := by decide +kernel
private theorem upper3101ProjectionD8Device6_left_0 : pluckerChunk 45 13 13 6 58 0 7 cML_upper3101ProjectionD8Device6_left rIL_upper3101ProjectionD8Device6_left 56 26 45 0 0 = (34412, 158689) := by decide +kernel
private theorem upper3101ProjectionD8Device6_left_1 : pluckerChunk 45 13 13 6 58 0 7 cML_upper3101ProjectionD8Device6_left rIL_upper3101ProjectionD8Device6_left 56 26 19 34412 158689 = (56332, 612624) := by decide +kernel
private theorem upper3101ProjectionD8Device6_left_2 : pluckerChunk 45 13 13 6 58 0 7 cML_upper3101ProjectionD8Device6_left rIL_upper3101ProjectionD8Device6_left 56 19 0 56332 612624 = (56700, 627022) := by decide +kernel
private theorem upper3101ProjectionD8Device6_left : pluckerUGFast 45 13 13 6 58 0 = (56700, 627022) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD8Device6_left root_upper3101ProjectionD8Device6_left cm_upper3101ProjectionD8Device6_left rl_upper3101ProjectionD8Device6_left
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device6_left_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device6_left_1]
  exact upper3101ProjectionD8Device6_left_2
theorem upper3101ProjectionD8Device6_ok : proved 3101 3200 upper3101ProjectionD8Device6 := by
  change skewCheck 3101 3200 99 0 ⟨33,45,13,13,6,1,93⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD8Device6_count upper3101ProjectionD8Device6_rank upper3101ProjectionD8Device6_left upper3101ProjectionD8Device6_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper3101ProjectionD8Device7 : Device := ⟨⟨81,111,32,32,14,32,204⟩, 459, 1⟩
private theorem upper3101ProjectionD8Device7_count : triStatsFast 111 32 32 14 = (27360, 1730425, 561650) := by decide +kernel
private theorem upper3101ProjectionD8Device7_rank_0 : triRankChunk 81 32 32 14 70 42 0 = 256479 := by decide +kernel
private theorem upper3101ProjectionD8Device7_rank_1 : triRankChunk 81 32 32 14 42 0 256479 = 652439 := by decide +kernel
private theorem upper3101ProjectionD8Device7_rank : triRankFastB 81 111 32 32 14 = 652439 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD8Device7_rank_0]
  exact upper3101ProjectionD8Device7_rank_1
private def cML_upper3101ProjectionD8Device7_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_upper3101ProjectionD8Device7_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_upper3101ProjectionD8Device7_right : cFastB 32 32 14 143 32 32 = 285 := by decide +kernel
private theorem root_upper3101ProjectionD8Device7_right : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_upper3101ProjectionD8Device7_right : buildCMid 32 32 14 143 (nmin (111 + 1) 32) 0 = cML_upper3101ProjectionD8Device7_right := by decide +kernel
private theorem rl_upper3101ProjectionD8Device7_right : buildRInf 32 285 200 1 = rIL_upper3101ProjectionD8Device7_right := by decide +kernel
private theorem upper3101ProjectionD8Device7_right_0 : pluckerChunk 111 32 32 14 143 32 16 cML_upper3101ProjectionD8Device7_right rIL_upper3101ProjectionD8Device7_right 285 26 149 0 0 = (117348, 4090176) := by decide +kernel
private theorem upper3101ProjectionD8Device7_right_1 : pluckerChunk 111 32 32 14 143 32 16 cML_upper3101ProjectionD8Device7_right rIL_upper3101ProjectionD8Device7_right 285 26 123 117348 4090176 = (488499, 20197129) := by decide +kernel
private theorem upper3101ProjectionD8Device7_right_2 : pluckerChunk 111 32 32 14 143 32 16 cML_upper3101ProjectionD8Device7_right rIL_upper3101ProjectionD8Device7_right 285 26 97 488499 20197129 = (688504, 33682873) := by decide +kernel
private theorem upper3101ProjectionD8Device7_right_3 : pluckerChunk 111 32 32 14 143 32 16 cML_upper3101ProjectionD8Device7_right rIL_upper3101ProjectionD8Device7_right 285 26 71 688504 33682873 = (719399, 36438115) := by decide +kernel
private theorem upper3101ProjectionD8Device7_right_4 : pluckerChunk 111 32 32 14 143 32 16 cML_upper3101ProjectionD8Device7_right rIL_upper3101ProjectionD8Device7_right 285 26 45 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem upper3101ProjectionD8Device7_right_5 : pluckerChunk 111 32 32 14 143 32 16 cML_upper3101ProjectionD8Device7_right rIL_upper3101ProjectionD8Device7_right 285 26 19 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem upper3101ProjectionD8Device7_right_6 : pluckerChunk 111 32 32 14 143 32 16 cML_upper3101ProjectionD8Device7_right rIL_upper3101ProjectionD8Device7_right 285 19 0 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem upper3101ProjectionD8Device7_right : pluckerUGFast 111 32 32 14 143 32 = (719399, 36438115) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD8Device7_right root_upper3101ProjectionD8Device7_right cm_upper3101ProjectionD8Device7_right rl_upper3101ProjectionD8Device7_right
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device7_right_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device7_right_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device7_right_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device7_right_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device7_right_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device7_right_5]
  exact upper3101ProjectionD8Device7_right_6
private def cML_upper3101ProjectionD8Device7_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_upper3101ProjectionD8Device7_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem cMF_upper3101ProjectionD8Device7_left : cFastB 32 32 14 143 32 32 = 285 := by decide +kernel
private theorem root_upper3101ProjectionD8Device7_left : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_upper3101ProjectionD8Device7_left : buildCMid 32 32 14 143 (nmin (111 + 1) 32) 0 = cML_upper3101ProjectionD8Device7_left := by decide +kernel
private theorem rl_upper3101ProjectionD8Device7_left : buildRInf 1 285 200 1 = rIL_upper3101ProjectionD8Device7_left := by decide +kernel
private theorem upper3101ProjectionD8Device7_left_0 : pluckerChunk 111 32 32 14 143 1 16 cML_upper3101ProjectionD8Device7_left rIL_upper3101ProjectionD8Device7_left 285 26 149 0 0 = (170947, 656802) := by decide +kernel
private theorem upper3101ProjectionD8Device7_left_1 : pluckerChunk 111 32 32 14 143 1 16 cML_upper3101ProjectionD8Device7_left rIL_upper3101ProjectionD8Device7_left 285 26 123 170947 656802 = (785120, 6566644) := by decide +kernel
private theorem upper3101ProjectionD8Device7_left_2 : pluckerChunk 111 32 32 14 143 1 16 cML_upper3101ProjectionD8Device7_left rIL_upper3101ProjectionD8Device7_left 285 26 97 785120 6566644 = (1265428, 21090031) := by decide +kernel
private theorem upper3101ProjectionD8Device7_left_3 : pluckerChunk 111 32 32 14 143 1 16 cML_upper3101ProjectionD8Device7_left rIL_upper3101ProjectionD8Device7_left 285 26 71 1265428 21090031 = (1553313, 37082046) := by decide +kernel
private theorem upper3101ProjectionD8Device7_left_4 : pluckerChunk 111 32 32 14 143 1 16 cML_upper3101ProjectionD8Device7_left rIL_upper3101ProjectionD8Device7_left 285 26 45 1553313 37082046 = (1653693, 45022727) := by decide +kernel
private theorem upper3101ProjectionD8Device7_left_5 : pluckerChunk 111 32 32 14 143 1 16 cML_upper3101ProjectionD8Device7_left rIL_upper3101ProjectionD8Device7_left 285 26 19 1653693 45022727 = (1657083, 45359511) := by decide +kernel
private theorem upper3101ProjectionD8Device7_left_6 : pluckerChunk 111 32 32 14 143 1 16 cML_upper3101ProjectionD8Device7_left rIL_upper3101ProjectionD8Device7_left 285 19 0 1657083 45359511 = (1657083, 45359511) := by decide +kernel
private theorem upper3101ProjectionD8Device7_left : pluckerUGFast 111 32 32 14 143 1 = (1657083, 45359511) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD8Device7_left root_upper3101ProjectionD8Device7_left cm_upper3101ProjectionD8Device7_left rl_upper3101ProjectionD8Device7_left
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device7_left_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device7_left_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device7_left_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device7_left_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device7_left_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device7_left_5]
  exact upper3101ProjectionD8Device7_left_6
theorem upper3101ProjectionD8Device7_ok : proved 3101 3200 upper3101ProjectionD8Device7 := by
  change skewCheck 3101 3200 459 1 ⟨81,111,32,32,14,32,204⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD8Device7_count upper3101ProjectionD8Device7_rank upper3101ProjectionD8Device7_left upper3101ProjectionD8Device7_right (by decide +kernel)

def upper3101ProjectionD8Device8 : Device := ⟨⟨69,94,29,29,12,9,59⟩, 229, 0⟩
private theorem upper3101ProjectionD8Device8_count : triStatsFast 94 29 29 12 = (18837, 1017120, 347282) := by decide +kernel
private theorem upper3101ProjectionD8Device8_rank_0 : triRankChunk 69 29 29 12 70 25 0 = 254120 := by decide +kernel
private theorem upper3101ProjectionD8Device8_rank_1 : triRankChunk 69 29 29 12 25 0 254120 = 382008 := by decide +kernel
private theorem upper3101ProjectionD8Device8_rank : triRankFastB 69 94 29 29 12 = 382008 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, upper3101ProjectionD8Device8_rank_0]
  exact upper3101ProjectionD8Device8_rank_1
private def cML_upper3101ProjectionD8Device8_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_upper3101ProjectionD8Device8_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226]
private theorem cMF_upper3101ProjectionD8Device8_right : cFastB 29 29 12 123 29 29 = 234 := by decide +kernel
private theorem root_upper3101ProjectionD8Device8_right : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_upper3101ProjectionD8Device8_right : buildCMid 29 29 12 123 (nmin (94 + 1) 29) 0 = cML_upper3101ProjectionD8Device8_right := by decide +kernel
private theorem rl_upper3101ProjectionD8Device8_right : buildRInf 9 234 200 1 = rIL_upper3101ProjectionD8Device8_right := by decide +kernel
private theorem upper3101ProjectionD8Device8_right_0 : pluckerChunk 94 29 29 12 123 9 15 cML_upper3101ProjectionD8Device8_right rIL_upper3101ProjectionD8Device8_right 234 26 126 0 0 = (127722, 1513728) := by decide +kernel
private theorem upper3101ProjectionD8Device8_right_1 : pluckerChunk 94 29 29 12 123 9 15 cML_upper3101ProjectionD8Device8_right rIL_upper3101ProjectionD8Device8_right 234 26 100 127722 1513728 = (475810, 9150388) := by decide +kernel
private theorem upper3101ProjectionD8Device8_right_2 : pluckerChunk 94 29 29 12 123 9 15 cML_upper3101ProjectionD8Device8_right rIL_upper3101ProjectionD8Device8_right 234 26 74 475810 9150388 = (672188, 18335317) := by decide +kernel
private theorem upper3101ProjectionD8Device8_right_3 : pluckerChunk 94 29 29 12 123 9 15 cML_upper3101ProjectionD8Device8_right rIL_upper3101ProjectionD8Device8_right 234 26 48 672188 18335317 = (718197, 21521113) := by decide +kernel
private theorem upper3101ProjectionD8Device8_right_4 : pluckerChunk 94 29 29 12 123 9 15 cML_upper3101ProjectionD8Device8_right rIL_upper3101ProjectionD8Device8_right 234 26 22 718197 21521113 = (718197, 21521113) := by decide +kernel
private theorem upper3101ProjectionD8Device8_right_5 : pluckerChunk 94 29 29 12 123 9 15 cML_upper3101ProjectionD8Device8_right rIL_upper3101ProjectionD8Device8_right 234 22 0 718197 21521113 = (718197, 21521113) := by decide +kernel
private theorem upper3101ProjectionD8Device8_right : pluckerUGFast 94 29 29 12 123 9 = (718197, 21521113) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD8Device8_right root_upper3101ProjectionD8Device8_right cm_upper3101ProjectionD8Device8_right rl_upper3101ProjectionD8Device8_right
  rw [show 29 + 123 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device8_right_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device8_right_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device8_right_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device8_right_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device8_right_4]
  exact upper3101ProjectionD8Device8_right_5
private def cML_upper3101ProjectionD8Device8_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_upper3101ProjectionD8Device8_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225]
private theorem cMF_upper3101ProjectionD8Device8_left : cFastB 29 29 12 123 29 29 = 234 := by decide +kernel
private theorem root_upper3101ProjectionD8Device8_left : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_upper3101ProjectionD8Device8_left : buildCMid 29 29 12 123 (nmin (94 + 1) 29) 0 = cML_upper3101ProjectionD8Device8_left := by decide +kernel
private theorem rl_upper3101ProjectionD8Device8_left : buildRInf 0 234 200 1 = rIL_upper3101ProjectionD8Device8_left := by decide +kernel
private theorem upper3101ProjectionD8Device8_left_0 : pluckerChunk 94 29 29 12 123 0 15 cML_upper3101ProjectionD8Device8_left rIL_upper3101ProjectionD8Device8_left 234 26 126 0 0 = (143283, 408015) := by decide +kernel
private theorem upper3101ProjectionD8Device8_left_1 : pluckerChunk 94 29 29 12 123 0 15 cML_upper3101ProjectionD8Device8_left rIL_upper3101ProjectionD8Device8_left 234 26 100 143283 408015 = (569279, 4419557) := by decide +kernel
private theorem upper3101ProjectionD8Device8_left_2 : pluckerChunk 94 29 29 12 123 0 15 cML_upper3101ProjectionD8Device8_left rIL_upper3101ProjectionD8Device8_left 234 26 74 569279 4419557 = (863787, 13496122) := by decide +kernel
private theorem upper3101ProjectionD8Device8_left_3 : pluckerChunk 94 29 29 12 123 0 15 cML_upper3101ProjectionD8Device8_left rIL_upper3101ProjectionD8Device8_left 234 26 48 863787 13496122 = (1000452, 21061574) := by decide +kernel
private theorem upper3101ProjectionD8Device8_left_4 : pluckerChunk 94 29 29 12 123 0 15 cML_upper3101ProjectionD8Device8_left rIL_upper3101ProjectionD8Device8_left 234 26 22 1000452 21061574 = (1016577, 22284796) := by decide +kernel
private theorem upper3101ProjectionD8Device8_left_5 : pluckerChunk 94 29 29 12 123 0 15 cML_upper3101ProjectionD8Device8_left rIL_upper3101ProjectionD8Device8_left 234 22 0 1016577 22284796 = (1016577, 22284796) := by decide +kernel
private theorem upper3101ProjectionD8Device8_left : pluckerUGFast 94 29 29 12 123 0 = (1016577, 22284796) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD8Device8_left root_upper3101ProjectionD8Device8_left cm_upper3101ProjectionD8Device8_left rl_upper3101ProjectionD8Device8_left
  rw [show 29 + 123 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device8_left_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device8_left_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device8_left_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device8_left_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device8_left_4]
  exact upper3101ProjectionD8Device8_left_5
theorem upper3101ProjectionD8Device8_ok : proved 3101 3200 upper3101ProjectionD8Device8 := by
  change skewCheck 3101 3200 229 0 ⟨69,94,29,29,12,9,59⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD8Device8_count upper3101ProjectionD8Device8_rank upper3101ProjectionD8Device8_left upper3101ProjectionD8Device8_right (by decide +kernel)

def upper3101ProjectionD8Device9 : Device := ⟨⟨44,60,18,18,7,4,62⟩, 229, 0⟩
private theorem upper3101ProjectionD8Device9_count : triStatsFast 60 18 18 7 = (4992, 171400, 56384) := by decide +kernel
private theorem upper3101ProjectionD8Device9_rank_0 : triRankChunk 44 18 18 7 61 0 0 = 65271 := by decide +kernel
private theorem upper3101ProjectionD8Device9_rank : triRankFastB 44 60 18 18 7 = 65271 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD8Device9_rank_0
private def cML_upper3101ProjectionD8Device9_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_upper3101ProjectionD8Device9_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91]
private theorem cMF_upper3101ProjectionD8Device9_right : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_upper3101ProjectionD8Device9_right : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_upper3101ProjectionD8Device9_right : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_upper3101ProjectionD8Device9_right := by decide +kernel
private theorem rl_upper3101ProjectionD8Device9_right : buildRInf 4 96 200 1 = rIL_upper3101ProjectionD8Device9_right := by decide +kernel
private theorem upper3101ProjectionD8Device9_right_0 : pluckerChunk 60 18 18 7 78 4 9 cML_upper3101ProjectionD8Device9_right rIL_upper3101ProjectionD8Device9_right 96 26 70 0 0 = (61987, 505103) := by decide +kernel
private theorem upper3101ProjectionD8Device9_right_1 : pluckerChunk 60 18 18 7 78 4 9 cML_upper3101ProjectionD8Device9_right rIL_upper3101ProjectionD8Device9_right 96 26 44 61987 505103 = (125219, 2058057) := by decide +kernel
private theorem upper3101ProjectionD8Device9_right_2 : pluckerChunk 60 18 18 7 78 4 9 cML_upper3101ProjectionD8Device9_right rIL_upper3101ProjectionD8Device9_right 96 26 18 125219 2058057 = (133050, 2408576) := by decide +kernel
private theorem upper3101ProjectionD8Device9_right_3 : pluckerChunk 60 18 18 7 78 4 9 cML_upper3101ProjectionD8Device9_right rIL_upper3101ProjectionD8Device9_right 96 18 0 133050 2408576 = (133050, 2408576) := by decide +kernel
private theorem upper3101ProjectionD8Device9_right : pluckerUGFast 60 18 18 7 78 4 = (133050, 2408576) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD8Device9_right root_upper3101ProjectionD8Device9_right cm_upper3101ProjectionD8Device9_right rl_upper3101ProjectionD8Device9_right
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device9_right_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device9_right_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device9_right_2]
  exact upper3101ProjectionD8Device9_right_3
private def cML_upper3101ProjectionD8Device9_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_upper3101ProjectionD8Device9_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_upper3101ProjectionD8Device9_left : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_upper3101ProjectionD8Device9_left : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_upper3101ProjectionD8Device9_left : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_upper3101ProjectionD8Device9_left := by decide +kernel
private theorem rl_upper3101ProjectionD8Device9_left : buildRInf 0 96 200 1 = rIL_upper3101ProjectionD8Device9_left := by decide +kernel
private theorem upper3101ProjectionD8Device9_left_0 : pluckerChunk 60 18 18 7 78 0 9 cML_upper3101ProjectionD8Device9_left rIL_upper3101ProjectionD8Device9_left 96 26 70 0 0 = (68546, 239389) := by decide +kernel
private theorem upper3101ProjectionD8Device9_left_1 : pluckerChunk 60 18 18 7 78 0 9 cML_upper3101ProjectionD8Device9_left rIL_upper3101ProjectionD8Device9_left 96 26 44 68546 239389 = (150859, 1666510) := by decide +kernel
private theorem upper3101ProjectionD8Device9_left_2 : pluckerChunk 60 18 18 7 78 0 9 cML_upper3101ProjectionD8Device9_left rIL_upper3101ProjectionD8Device9_left 96 26 18 150859 1666510 = (171250, 2463168) := by decide +kernel
private theorem upper3101ProjectionD8Device9_left_3 : pluckerChunk 60 18 18 7 78 0 9 cML_upper3101ProjectionD8Device9_left rIL_upper3101ProjectionD8Device9_left 96 18 0 171250 2463168 = (171250, 2463168) := by decide +kernel
private theorem upper3101ProjectionD8Device9_left : pluckerUGFast 60 18 18 7 78 0 = (171250, 2463168) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD8Device9_left root_upper3101ProjectionD8Device9_left cm_upper3101ProjectionD8Device9_left rl_upper3101ProjectionD8Device9_left
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device9_left_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device9_left_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device9_left_2]
  exact upper3101ProjectionD8Device9_left_3
theorem upper3101ProjectionD8Device9_ok : proved 3101 3200 upper3101ProjectionD8Device9 := by
  change skewCheck 3101 3200 229 0 ⟨44,60,18,18,7,4,62⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD8Device9_count upper3101ProjectionD8Device9_rank upper3101ProjectionD8Device9_left upper3101ProjectionD8Device9_right (by decide +kernel)

def upper3101ProjectionD8Device10 : Device := ⟨⟨32,44,12,12,4,0,58⟩, 229, 0⟩
private theorem upper3101ProjectionD8Device10_count : triStatsFast 44 12 12 4 = (1755, 43680, 12870) := by decide +kernel
private theorem upper3101ProjectionD8Device10_rank_0 : triRankChunk 32 12 12 4 45 0 0 = 16900 := by decide +kernel
private theorem upper3101ProjectionD8Device10_rank : triRankFastB 32 44 12 12 4 = 16900 := by
  apply triRankFastB_of_chunk
  exact upper3101ProjectionD8Device10_rank_0
private def cML_upper3101ProjectionD8Device10_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_upper3101ProjectionD8Device10_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_upper3101ProjectionD8Device10_right : cFastB 12 12 4 56 12 12 = 45 := by decide +kernel
private theorem root_upper3101ProjectionD8Device10_right : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_upper3101ProjectionD8Device10_right : buildCMid 12 12 4 56 (nmin (44 + 1) 12) 0 = cML_upper3101ProjectionD8Device10_right := by decide +kernel
private theorem rl_upper3101ProjectionD8Device10_right : buildRInf 0 45 200 1 = rIL_upper3101ProjectionD8Device10_right := by decide +kernel
private theorem upper3101ProjectionD8Device10_right_0 : pluckerChunk 44 12 12 4 56 0 6 cML_upper3101ProjectionD8Device10_right rIL_upper3101ProjectionD8Device10_right 45 26 42 0 0 = (28153, 144652) := by decide +kernel
private theorem upper3101ProjectionD8Device10_right_1 : pluckerChunk 44 12 12 4 56 0 6 cML_upper3101ProjectionD8Device10_right rIL_upper3101ProjectionD8Device10_right 45 26 16 28153 144652 = (43480, 478158) := by decide +kernel
private theorem upper3101ProjectionD8Device10_right_2 : pluckerChunk 44 12 12 4 56 0 6 cML_upper3101ProjectionD8Device10_right rIL_upper3101ProjectionD8Device10_right 45 16 0 43480 478158 = (43569, 481753) := by decide +kernel
private theorem upper3101ProjectionD8Device10_right : pluckerUGFast 44 12 12 4 56 0 = (43569, 481753) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD8Device10_right root_upper3101ProjectionD8Device10_right cm_upper3101ProjectionD8Device10_right rl_upper3101ProjectionD8Device10_right
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device10_right_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device10_right_1]
  exact upper3101ProjectionD8Device10_right_2
private def cML_upper3101ProjectionD8Device10_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_upper3101ProjectionD8Device10_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_upper3101ProjectionD8Device10_left : cFastB 12 12 4 56 12 12 = 45 := by decide +kernel
private theorem root_upper3101ProjectionD8Device10_left : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_upper3101ProjectionD8Device10_left : buildCMid 12 12 4 56 (nmin (44 + 1) 12) 0 = cML_upper3101ProjectionD8Device10_left := by decide +kernel
private theorem rl_upper3101ProjectionD8Device10_left : buildRInf 0 45 200 1 = rIL_upper3101ProjectionD8Device10_left := by decide +kernel
private theorem upper3101ProjectionD8Device10_left_0 : pluckerChunk 44 12 12 4 56 0 6 cML_upper3101ProjectionD8Device10_left rIL_upper3101ProjectionD8Device10_left 45 26 42 0 0 = (28153, 144652) := by decide +kernel
private theorem upper3101ProjectionD8Device10_left_1 : pluckerChunk 44 12 12 4 56 0 6 cML_upper3101ProjectionD8Device10_left rIL_upper3101ProjectionD8Device10_left 45 26 16 28153 144652 = (43480, 478158) := by decide +kernel
private theorem upper3101ProjectionD8Device10_left_2 : pluckerChunk 44 12 12 4 56 0 6 cML_upper3101ProjectionD8Device10_left rIL_upper3101ProjectionD8Device10_left 45 16 0 43480 478158 = (43569, 481753) := by decide +kernel
private theorem upper3101ProjectionD8Device10_left : pluckerUGFast 44 12 12 4 56 0 = (43569, 481753) := by
  apply pluckerUGFast_of_chunk cMF_upper3101ProjectionD8Device10_left root_upper3101ProjectionD8Device10_left cm_upper3101ProjectionD8Device10_left rl_upper3101ProjectionD8Device10_left
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device10_left_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, upper3101ProjectionD8Device10_left_1]
  exact upper3101ProjectionD8Device10_left_2
theorem upper3101ProjectionD8Device10_ok : proved 3101 3200 upper3101ProjectionD8Device10 := by
  change skewCheck 3101 3200 229 0 ⟨32,44,12,12,4,0,58⟩ = true
  exact skewCheck_of_vals upper3101ProjectionD8Device10_count upper3101ProjectionD8Device10_rank upper3101ProjectionD8Device10_left upper3101ProjectionD8Device10_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece1
