import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet13 : Device := ⟨⟨112, 153, 46, 46, 17, 15, 143⟩, 8500000, 17⟩

private def cML_z13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537, 539]
private def rIL_z13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem hMF_z13 : cFastB 46 46 17 199 46 46 = 540 := by decide +kernel
private theorem hsB_z13 : Nat.sqrt 540 = 23 := by decide +kernel
private theorem hML_z13 : buildCMid 46 46 17 199 (nmin (153 + 1) 46) 0 = cML_z13 := by decide +kernel
private theorem hRL_z13 : buildRInf 17 540 200 1 = rIL_z13 := by decide +kernel
private theorem hPK_z13_0 : pluckerChunk 153 46 46 17 199 17 23 cML_z13 rIL_z13 540 40 205 0 0 = (703250, 14802613) := by decide +kernel
private theorem hPK_z13_1 : pluckerChunk 153 46 46 17 199 17 23 cML_z13 rIL_z13 540 40 165 703250 14802613 = (2691287, 87514059) := by decide +kernel
private theorem hPK_z13_2 : pluckerChunk 153 46 46 17 199 17 23 cML_z13 rIL_z13 540 40 125 2691287 87514059 = (3861727, 175158739) := by decide +kernel
private theorem hPK_z13_3 : pluckerChunk 153 46 46 17 199 17 23 cML_z13 rIL_z13 540 40 85 3861727 175158739 = (4188833, 211314038) := by decide +kernel
private theorem hPK_z13_4 : pluckerChunk 153 46 46 17 199 17 23 cML_z13 rIL_z13 540 40 45 4188833 211314038 = (4189212, 211369626) := by decide +kernel
private theorem hPK_z13_5 : pluckerChunk 153 46 46 17 199 17 23 cML_z13 rIL_z13 540 40 5 4189212 211369626 = (4189212, 211369626) := by decide +kernel
private theorem hPK_z13_6 : pluckerChunk 153 46 46 17 199 17 23 cML_z13 rIL_z13 540 5 0 4189212 211369626 = (4189212, 211369626) := by decide +kernel
private theorem hPK_z13 : pluckerUGFast 153 46 46 17 199 17 = (4189212, 211369626) := by
  apply pluckerUGFast_of_chunk hMF_z13 hsB_z13 hML_z13 hRL_z13
  rw [show 46 + 199 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_0]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_1]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_2]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_3]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_4]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_5]
  exact hPK_z13_6
private def cML_v13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537, 539]
private def rIL_v13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510]
private theorem hMF_v13 : cFastB 46 46 17 199 46 46 = 540 := by decide +kernel
private theorem hsB_v13 : Nat.sqrt 540 = 23 := by decide +kernel
private theorem hML_v13 : buildCMid 46 46 17 199 (nmin (153 + 1) 46) 0 = cML_v13 := by decide +kernel
private theorem hRL_v13 : buildRInf 15 540 200 1 = rIL_v13 := by decide +kernel
private theorem hTS_v13 : triStatsFast 153 46 46 17 = (70740, 6197625, 2046381) := by decide +kernel
private theorem hTR_v13_0 : triRankChunk 112 46 46 17 80 74 0 = 530343 := by decide +kernel
private theorem hTR_v13_1 : triRankChunk 112 46 46 17 74 0 530343 = 2320503 := by decide +kernel
private theorem hTR_v13 : triRankFastB 112 153 46 46 17 = 2320503 := by
  apply triRankFastB_of_chunk
  rw [show 153 + 1 = 80 + 74 by decide, triRankChunk_add, Nat.zero_add, hTR_v13_0]
  exact hTR_v13_1
private theorem hPK_v13_0 : pluckerChunk 153 46 46 17 199 15 23 cML_v13 rIL_v13 540 40 205 0 0 = (715124, 13621637) := by decide +kernel
private theorem hPK_v13_1 : pluckerChunk 153 46 46 17 199 15 23 cML_v13 rIL_v13 540 40 165 715124 13621637 = (2749843, 83624165) := by decide +kernel
private theorem hPK_v13_2 : pluckerChunk 153 46 46 17 199 15 23 cML_v13 rIL_v13 540 40 125 2749843 83624165 = (3969243, 172231965) := by decide +kernel
private theorem hPK_v13_3 : pluckerChunk 153 46 46 17 199 15 23 cML_v13 rIL_v13 540 40 85 3969243 172231965 = (4339214, 212467733) := by decide +kernel
private theorem hPK_v13_4 : pluckerChunk 153 46 46 17 199 15 23 cML_v13 rIL_v13 540 40 45 4339214 212467733 = (4340848, 212701846) := by decide +kernel
private theorem hPK_v13_5 : pluckerChunk 153 46 46 17 199 15 23 cML_v13 rIL_v13 540 40 5 4340848 212701846 = (4340848, 212701846) := by decide +kernel
private theorem hPK_v13_6 : pluckerChunk 153 46 46 17 199 15 23 cML_v13 rIL_v13 540 5 0 4340848 212701846 = (4340848, 212701846) := by decide +kernel
private theorem hPK_v13 : pluckerUGFast 153 46 46 17 199 15 = (4340848, 212701846) := by
  apply pluckerUGFast_of_chunk hMF_v13 hsB_v13 hML_v13 hRL_v13
  rw [show 46 + 199 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_0]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_1]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_2]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_3]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_4]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_5]
  exact hPK_v13_6

theorem entry13_2751 : proved 2751 2900 sheet13 := by
  change skewCheck 2751 2900 8500000 17 ⟨112, 153, 46, 46, 17, 15, 143⟩ = true
  exact skewCheck_of_vals hTS_v13 hTR_v13 hPK_z13 hPK_v13 (by decide +kernel)

def sheet41 : Device := ⟨⟨79, 108, 32, 32, 13, 22, 209⟩, 459, 1⟩

private def cML_z41 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_z41 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem hMF_z41 : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem hsB_z41 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_z41 : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_z41 := by decide +kernel
private theorem hRL_z41 : buildRInf 1 280 200 1 = rIL_z41 := by decide +kernel
private theorem hPK_z41_0 : pluckerChunk 108 32 32 13 140 1 16 cML_z41 rIL_z41 280 40 132 0 0 = (482287, 2672788) := by decide +kernel
private theorem hPK_z41_1 : pluckerChunk 108 32 32 13 140 1 16 cML_z41 rIL_z41 280 40 92 482287 2672788 = (1223945, 21161159) := by decide +kernel
private theorem hPK_z41_2 : pluckerChunk 108 32 32 13 140 1 16 cML_z41 rIL_z41 280 40 52 1223945 21161159 = (1523615, 39513787) := by decide +kernel
private theorem hPK_z41_3 : pluckerChunk 108 32 32 13 140 1 16 cML_z41 rIL_z41 280 40 12 1523615 39513787 = (1537010, 40730395) := by decide +kernel
private theorem hPK_z41_4 : pluckerChunk 108 32 32 13 140 1 16 cML_z41 rIL_z41 280 12 0 1537010 40730395 = (1537010, 40730395) := by decide +kernel
private theorem hPK_z41 : pluckerUGFast 108 32 32 13 140 1 = (1537010, 40730395) := by
  apply pluckerUGFast_of_chunk hMF_z41 hsB_z41 hML_z41 hRL_z41
  rw [show 32 + 140 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_z41_0]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_z41_1]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z41_2]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z41_3]
  exact hPK_z41_4
private def cML_v41 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_v41 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem hMF_v41 : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem hsB_v41 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_v41 : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_v41 := by decide +kernel
private theorem hRL_v41 : buildRInf 22 280 200 1 = rIL_v41 := by decide +kernel
private theorem hTS_v41 : triStatsFast 108 32 32 13 = (26040, 1607550, 529725) := by decide +kernel
private theorem hTR_v41_0 : triRankChunk 79 32 32 13 80 29 0 = 390136 := by decide +kernel
private theorem hTR_v41_1 : triRankChunk 79 32 32 13 29 0 390136 = 605041 := by decide +kernel
private theorem hTR_v41 : triRankFastB 79 108 32 32 13 = 605041 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_v41_0]
  exact hTR_v41_1
private theorem hPK_v41_0 : pluckerChunk 108 32 32 13 140 22 16 cML_v41 rIL_v41 280 40 132 0 0 = (365495, 9966374) := by decide +kernel
private theorem hPK_v41_1 : pluckerChunk 108 32 32 13 140 22 16 cML_v41 rIL_v41 280 40 92 365495 9966374 = (800895, 32198774) := by decide +kernel
private theorem hPK_v41_2 : pluckerChunk 108 32 32 13 140 22 16 cML_v41 rIL_v41 280 40 52 800895 32198774 = (853665, 36548981) := by decide +kernel
private theorem hPK_v41_3 : pluckerChunk 108 32 32 13 140 22 16 cML_v41 rIL_v41 280 40 12 853665 36548981 = (853665, 36548981) := by decide +kernel
private theorem hPK_v41_4 : pluckerChunk 108 32 32 13 140 22 16 cML_v41 rIL_v41 280 12 0 853665 36548981 = (853665, 36548981) := by decide +kernel
private theorem hPK_v41 : pluckerUGFast 108 32 32 13 140 22 = (853665, 36548981) := by
  apply pluckerUGFast_of_chunk hMF_v41 hsB_v41 hML_v41 hRL_v41
  rw [show 32 + 140 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_v41_0]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_v41_1]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v41_2]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v41_3]
  exact hPK_v41_4

theorem entry41_2031 : proved 2031 2340 sheet41 := by
  change skewCheck 2031 2340 459 1 ⟨79, 108, 32, 32, 13, 22, 209⟩ = true
  exact skewCheck_of_vals hTS_v41 hTR_v41 hPK_z41 hPK_v41 (by decide +kernel)

def sheet69 : Device := ⟨⟨73, 99, 31, 31, 13, 10, 87⟩, 269, 2⟩

private def cML_z69 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_z69 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263]
private theorem hMF_z69 : cFastB 31 31 13 130 31 31 = 266 := by decide +kernel
private theorem hsB_z69 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem hML_z69 : buildCMid 31 31 13 130 (nmin (99 + 1) 31) 0 = cML_z69 := by decide +kernel
private theorem hRL_z69 : buildRInf 2 266 200 1 = rIL_z69 := by decide +kernel
private theorem hPK_z69_0 : pluckerChunk 99 31 31 13 130 2 16 cML_z69 rIL_z69 266 40 121 0 0 = (419809, 2839520) := by decide +kernel
private theorem hPK_z69_1 : pluckerChunk 99 31 31 13 130 2 16 cML_z69 rIL_z69 266 40 81 419809 2839520 = (1000058, 18859229) := by decide +kernel
private theorem hPK_z69_2 : pluckerChunk 99 31 31 13 130 2 16 cML_z69 rIL_z69 266 40 41 1000058 18859229 = (1166993, 29221129) := by decide +kernel
private theorem hPK_z69_3 : pluckerChunk 99 31 31 13 130 2 16 cML_z69 rIL_z69 266 40 1 1166993 29221129 = (1167354, 29254706) := by decide +kernel
private theorem hPK_z69_4 : pluckerChunk 99 31 31 13 130 2 16 cML_z69 rIL_z69 266 1 0 1167354 29254706 = (1167354, 29254706) := by decide +kernel
private theorem hPK_z69 : pluckerUGFast 99 31 31 13 130 2 = (1167354, 29254706) := by
  apply pluckerUGFast_of_chunk hMF_z69 hsB_z69 hML_z69 hRL_z69
  rw [show 31 + 130 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_z69_0]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z69_1]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z69_2]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z69_3]
  exact hPK_z69_4
private def cML_v69 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_v69 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255]
private theorem hMF_v69 : cFastB 31 31 13 130 31 31 = 266 := by decide +kernel
private theorem hsB_v69 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem hML_v69 : buildCMid 31 31 13 130 (nmin (99 + 1) 31) 0 = cML_v69 := by decide +kernel
private theorem hRL_v69 : buildRInf 10 266 200 1 = rIL_v69 := by decide +kernel
private theorem hTS_v69 : triStatsFast 99 31 31 13 = (22477, 1280657, 443744) := by decide +kernel
private theorem hTR_v69_0 : triRankChunk 73 31 31 13 80 20 0 = 396247 := by decide +kernel
private theorem hTR_v69_1 : triRankChunk 73 31 31 13 20 0 396247 = 483574 := by decide +kernel
private theorem hTR_v69 : triRankFastB 73 99 31 31 13 = 483574 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_v69_0]
  exact hTR_v69_1
private theorem hPK_v69_0 : pluckerChunk 99 31 31 13 130 10 16 cML_v69 rIL_v69 266 40 121 0 0 = (374220, 5756103) := by decide +kernel
private theorem hPK_v69_1 : pluckerChunk 99 31 31 13 130 10 16 cML_v69 rIL_v69 266 40 81 374220 5756103 = (821300, 23447923) := by decide +kernel
private theorem hPK_v69_2 : pluckerChunk 99 31 31 13 130 10 16 cML_v69 rIL_v69 266 40 41 821300 23447923 = (888970, 28281203) := by decide +kernel
private theorem hPK_v69_3 : pluckerChunk 99 31 31 13 130 10 16 cML_v69 rIL_v69 266 40 1 888970 28281203 = (888970, 28281203) := by decide +kernel
private theorem hPK_v69_4 : pluckerChunk 99 31 31 13 130 10 16 cML_v69 rIL_v69 266 1 0 888970 28281203 = (888970, 28281203) := by decide +kernel
private theorem hPK_v69 : pluckerUGFast 99 31 31 13 130 10 = (888970, 28281203) := by
  apply pluckerUGFast_of_chunk hMF_v69 hsB_v69 hML_v69 hRL_v69
  rw [show 31 + 130 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_v69_0]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v69_1]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v69_2]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v69_3]
  exact hPK_v69_4

theorem entry69_2601 : proved 2601 2750 sheet69 := by
  change skewCheck 2601 2750 269 2 ⟨73, 99, 31, 31, 13, 10, 87⟩ = true
  exact skewCheck_of_vals hTS_v69 hTR_v69 hPK_z69 hPK_v69 (by decide +kernel)

def sheet97 : Device := ⟨⟨62, 85, 24, 24, 9, 16, 171⟩, 279, 1⟩

private def cML_z97 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_z97 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153]
private theorem hMF_z97 : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem hsB_z97 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem hML_z97 : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_z97 := by decide +kernel
private theorem hRL_z97 : buildRInf 1 160 200 1 = rIL_z97 := by decide +kernel
private theorem hPK_z97_0 : pluckerChunk 85 24 24 9 109 1 12 cML_z97 rIL_z97 160 40 93 0 0 = (265959, 1917151) := by decide +kernel
private theorem hPK_z97_1 : pluckerChunk 85 24 24 9 109 1 12 cML_z97 rIL_z97 160 40 53 265959 1917151 = (511168, 9805169) := by decide +kernel
private theorem hPK_z97_2 : pluckerChunk 85 24 24 9 109 1 12 cML_z97 rIL_z97 160 40 13 511168 9805169 = (540620, 11651825) := by decide +kernel
private theorem hPK_z97_3 : pluckerChunk 85 24 24 9 109 1 12 cML_z97 rIL_z97 160 13 0 540620 11651825 = (540620, 11651825) := by decide +kernel
private theorem hPK_z97 : pluckerUGFast 85 24 24 9 109 1 = (540620, 11651825) := by
  apply pluckerUGFast_of_chunk hMF_z97 hsB_z97 hML_z97 hRL_z97
  rw [show 24 + 109 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_z97_0]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_z97_1]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_z97_2]
  exact hPK_z97_3
private def cML_v97 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_v97 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem hMF_v97 : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem hsB_v97 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem hML_v97 : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_v97 := by decide +kernel
private theorem hRL_v97 : buildRInf 16 160 200 1 = rIL_v97 := by decide +kernel
private theorem hTS_v97 : triStatsFast 85 24 24 9 = (11840, 571880, 178430) := by decide +kernel
private theorem hTR_v97_0 : triRankChunk 62 24 24 9 80 6 0 = 214353 := by decide +kernel
private theorem hTR_v97_1 : triRankChunk 62 24 24 9 6 0 214353 = 217615 := by decide +kernel
private theorem hTR_v97 : triRankFastB 62 85 24 24 9 = 217615 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_v97_0]
  exact hTR_v97_1
private theorem hPK_v97_0 : pluckerChunk 85 24 24 9 109 16 12 cML_v97 rIL_v97 160 40 93 0 0 = (199845, 4732680) := by decide +kernel
private theorem hPK_v97_1 : pluckerChunk 85 24 24 9 109 16 12 cML_v97 rIL_v97 160 40 53 199845 4732680 = (320640, 10624439) := by decide +kernel
private theorem hPK_v97_2 : pluckerChunk 85 24 24 9 109 16 12 cML_v97 rIL_v97 160 40 13 320640 10624439 = (320797, 10637052) := by decide +kernel
private theorem hPK_v97_3 : pluckerChunk 85 24 24 9 109 16 12 cML_v97 rIL_v97 160 13 0 320797 10637052 = (320797, 10637052) := by decide +kernel
private theorem hPK_v97 : pluckerUGFast 85 24 24 9 109 16 = (320797, 10637052) := by
  apply pluckerUGFast_of_chunk hMF_v97 hsB_v97 hML_v97 hRL_v97
  rw [show 24 + 109 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_v97_0]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_v97_1]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_v97_2]
  exact hPK_v97_3

theorem entry97_3201 : proved 3201 3429 sheet97 := by
  change skewCheck 3201 3429 279 1 ⟨62, 85, 24, 24, 9, 16, 171⟩ = true
  exact skewCheck_of_vals hTS_v97 hTR_v97 hPK_z97 hPK_v97 (by decide +kernel)

def sheet125 : Device := ⟨⟨55, 75, 23, 23, 9, 2, 128⟩, 119, 1⟩

private def cML_z125 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_z125 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem hMF_z125 : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem hsB_z125 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem hML_z125 : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_z125 := by decide +kernel
private theorem hRL_z125 : buildRInf 1 150 200 1 = rIL_z125 := by decide +kernel
private theorem hPK_z125_0 : pluckerChunk 75 23 23 9 98 1 12 cML_z125 rIL_z125 150 40 81 0 0 = (217706, 1614909) := by decide +kernel
private theorem hPK_z125_1 : pluckerChunk 75 23 23 9 98 1 12 cML_z125 rIL_z125 150 40 41 217706 1614909 = (384527, 6929052) := by decide +kernel
private theorem hPK_z125_2 : pluckerChunk 75 23 23 9 98 1 12 cML_z125 rIL_z125 150 40 1 384527 6929052 = (391291, 7339971) := by decide +kernel
private theorem hPK_z125_3 : pluckerChunk 75 23 23 9 98 1 12 cML_z125 rIL_z125 150 1 0 391291 7339971 = (391291, 7339971) := by decide +kernel
private theorem hPK_z125 : pluckerUGFast 75 23 23 9 98 1 = (391291, 7339971) := by
  apply pluckerUGFast_of_chunk hMF_z125 hsB_z125 hML_z125 hRL_z125
  rw [show 23 + 98 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z125_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z125_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z125_2]
  exact hPK_z125_3
private def cML_v125 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_v125 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147]
private theorem hMF_v125 : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem hsB_v125 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem hML_v125 : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_v125 := by decide +kernel
private theorem hRL_v125 : buildRInf 2 150 200 1 = rIL_v125 := by decide +kernel
private theorem hTS_v125 : triStatsFast 75 23 23 9 = (9675, 416425, 140120) := by decide +kernel
private theorem hTR_v125_0 : triRankChunk 55 23 23 9 76 0 0 = 156921 := by decide +kernel
private theorem hTR_v125 : triRankFastB 55 75 23 23 9 = 156921 := by
  apply triRankFastB_of_chunk
  exact hTR_v125_0
private theorem hPK_v125_0 : pluckerChunk 75 23 23 9 98 2 12 cML_v125 rIL_v125 150 40 81 0 0 = (212258, 1865235) := by decide +kernel
private theorem hPK_v125_1 : pluckerChunk 75 23 23 9 98 2 12 cML_v125 rIL_v125 150 40 41 212258 1865235 = (365953, 7046974) := by decide +kernel
private theorem hPK_v125_2 : pluckerChunk 75 23 23 9 98 2 12 cML_v125 rIL_v125 150 40 1 365953 7046974 = (370174, 7311187) := by decide +kernel
private theorem hPK_v125_3 : pluckerChunk 75 23 23 9 98 2 12 cML_v125 rIL_v125 150 1 0 370174 7311187 = (370174, 7311187) := by decide +kernel
private theorem hPK_v125 : pluckerUGFast 75 23 23 9 98 2 = (370174, 7311187) := by
  apply pluckerUGFast_of_chunk hMF_v125 hsB_v125 hML_v125 hRL_v125
  rw [show 23 + 98 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v125_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v125_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v125_2]
  exact hPK_v125_3

theorem entry125_2031 : proved 2031 2340 sheet125 := by
  change skewCheck 2031 2340 119 1 ⟨55, 75, 23, 23, 9, 2, 128⟩ = true
  exact skewCheck_of_vals hTS_v125 hTR_v125 hPK_z125 hPK_v125 (by decide +kernel)

def sheet153 : Device := ⟨⟨46, 63, 19, 19, 8, 5, 65⟩, 319, 0⟩

private def cML_z153 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_z153 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100]
private theorem hMF_z153 : cFastB 19 19 8 82 19 19 = 108 := by decide +kernel
private theorem hsB_z153 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem hML_z153 : buildCMid 19 19 8 82 (nmin (63 + 1) 19) 0 = cML_z153 := by decide +kernel
private theorem hRL_z153 : buildRInf 0 108 200 1 = rIL_z153 := by decide +kernel
private theorem hPK_z153_0 : pluckerChunk 63 19 19 8 82 0 10 cML_z153 rIL_z153 108 40 61 0 0 = (141517, 1004293) := by decide +kernel
private theorem hPK_z153_1 : pluckerChunk 63 19 19 8 82 0 10 cML_z153 rIL_z153 108 40 21 141517 1004293 = (212277, 3187402) := by decide +kernel
private theorem hPK_z153_2 : pluckerChunk 63 19 19 8 82 0 10 cML_z153 rIL_z153 108 21 0 212277 3187402 = (212311, 3189456) := by decide +kernel
private theorem hPK_z153 : pluckerUGFast 63 19 19 8 82 0 = (212311, 3189456) := by
  apply pluckerUGFast_of_chunk hMF_z153 hsB_z153 hML_z153 hRL_z153
  rw [show 19 + 82 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_z153_0]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_z153_1]
  exact hPK_z153_2
private def cML_v153 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_v153 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99]
private theorem hMF_v153 : cFastB 19 19 8 82 19 19 = 108 := by decide +kernel
private theorem hsB_v153 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem hML_v153 : buildCMid 19 19 8 82 (nmin (63 + 1) 19) 0 = cML_v153 := by decide +kernel
private theorem hRL_v153 : buildRInf 5 108 200 1 = rIL_v153 := by decide +kernel
private theorem hTS_v153 : triStatsFast 63 19 19 8 = (5886, 212364, 70914) := by decide +kernel
private theorem hTR_v153_0 : triRankChunk 46 19 19 8 64 0 0 = 79829 := by decide +kernel
private theorem hTR_v153 : triRankFastB 46 63 19 19 8 = 79829 := by
  apply triRankFastB_of_chunk
  exact hTR_v153_0
private theorem hPK_v153_0 : pluckerChunk 63 19 19 8 82 5 10 cML_v153 rIL_v153 108 40 61 0 0 = (119676, 1656180) := by decide +kernel
private theorem hPK_v153_1 : pluckerChunk 63 19 19 8 82 5 10 cML_v153 rIL_v153 108 40 21 119676 1656180 = (158411, 3101680) := by decide +kernel
private theorem hPK_v153_2 : pluckerChunk 63 19 19 8 82 5 10 cML_v153 rIL_v153 108 21 0 158411 3101680 = (158411, 3101680) := by decide +kernel
private theorem hPK_v153 : pluckerUGFast 63 19 19 8 82 5 = (158411, 3101680) := by
  apply pluckerUGFast_of_chunk hMF_v153 hsB_v153 hML_v153 hRL_v153
  rw [show 19 + 82 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_v153_0]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_v153_1]
  exact hPK_v153_2

theorem entry153_2901 : proved 2901 3200 sheet153 := by
  change skewCheck 2901 3200 319 0 ⟨46, 63, 19, 19, 8, 5, 65⟩ = true
  exact skewCheck_of_vals hTS_v153 hTR_v153 hPK_z153 hPK_v153 (by decide +kernel)

def sheet181 : Device := ⟨⟨38, 52, 15, 15, 5, 2, 58⟩, 319, 0⟩

private def cML_z181 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_z181 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_z181 : cFastB 15 15 5 67 15 15 = 66 := by decide +kernel
private theorem hsB_z181 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem hML_z181 : buildCMid 15 15 5 67 (nmin (52 + 1) 15) 0 = cML_z181 := by decide +kernel
private theorem hRL_z181 : buildRInf 0 66 200 1 = rIL_z181 := by decide +kernel
private theorem hPK_z181_0 : pluckerChunk 52 15 15 5 67 0 8 cML_z181 rIL_z181 66 40 42 0 0 = (72367, 621714) := by decide +kernel
private theorem hPK_z181_1 : pluckerChunk 52 15 15 5 67 0 8 cML_z181 rIL_z181 66 40 2 72367 621714 = (88615, 1129891) := by decide +kernel
private theorem hPK_z181_2 : pluckerChunk 52 15 15 5 67 0 8 cML_z181 rIL_z181 66 2 0 88615 1129891 = (88615, 1129891) := by decide +kernel
private theorem hPK_z181 : pluckerUGFast 52 15 15 5 67 0 = (88615, 1129891) := by
  apply pluckerUGFast_of_chunk hMF_z181 hsB_z181 hML_z181 hRL_z181
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z181_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z181_1]
  exact hPK_z181_2
private def cML_v181 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_v181 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63]
private theorem hMF_v181 : cFastB 15 15 5 67 15 15 = 66 := by decide +kernel
private theorem hsB_v181 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem hML_v181 : buildCMid 15 15 5 67 (nmin (52 + 1) 15) 0 = cML_v181 := by decide +kernel
private theorem hRL_v181 : buildRInf 2 66 200 1 = rIL_v181 := by decide +kernel
private theorem hTS_v181 : triStatsFast 52 15 15 5 = (3003, 88913, 27585) := by decide +kernel
private theorem hTR_v181_0 : triRankChunk 38 15 15 5 53 0 0 = 34116 := by decide +kernel
private theorem hTR_v181 : triRankFastB 38 52 15 15 5 = 34116 := by
  apply triRankFastB_of_chunk
  exact hTR_v181_0
private theorem hPK_v181_0 : pluckerChunk 52 15 15 5 67 2 8 cML_v181 rIL_v181 66 40 42 0 0 = (65376, 755757) := by decide +kernel
private theorem hPK_v181_1 : pluckerChunk 52 15 15 5 67 2 8 cML_v181 rIL_v181 66 40 2 65376 755757 = (75912, 1116963) := by decide +kernel
private theorem hPK_v181_2 : pluckerChunk 52 15 15 5 67 2 8 cML_v181 rIL_v181 66 2 0 75912 1116963 = (75912, 1116963) := by decide +kernel
private theorem hPK_v181 : pluckerUGFast 52 15 15 5 67 2 = (75912, 1116963) := by
  apply pluckerUGFast_of_chunk hMF_v181 hsB_v181 hML_v181 hRL_v181
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v181_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v181_1]
  exact hPK_v181_2

theorem entry181_3201 : proved 3201 3429 sheet181 := by
  change skewCheck 3201 3429 319 0 ⟨38, 52, 15, 15, 5, 2, 58⟩ = true
  exact skewCheck_of_vals hTS_v181 hTR_v181 hPK_z181 hPK_v181 (by decide +kernel)

def sheet209 : Device := ⟨⟨33, 45, 13, 13, 5, 0, 78⟩, 319, 0⟩

private def cML_z209 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_z209 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_z209 : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem hsB_z209 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_z209 : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_z209 := by decide +kernel
private theorem hRL_z209 : buildRInf 0 54 200 1 = rIL_z209 := by decide +kernel
private theorem hPK_z209_0 : pluckerChunk 45 13 13 5 58 0 7 cML_z209 rIL_z209 54 40 31 0 0 = (49146, 437433) := by decide +kernel
private theorem hPK_z209_1 : pluckerChunk 45 13 13 5 58 0 7 cML_z209 rIL_z209 54 31 0 49146 437433 = (54628, 605457) := by decide +kernel
private theorem hPK_z209 : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk hMF_z209 hsB_z209 hML_z209 hRL_z209
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_z209_0]
  exact hPK_z209_1
private def cML_v209 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_v209 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_v209 : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem hsB_v209 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_v209 : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_v209 := by decide +kernel
private theorem hRL_v209 : buildRInf 0 54 200 1 = rIL_v209 := by decide +kernel
private theorem hTS_v209 : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel
private theorem hTR_v209_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
private theorem hTR_v209 : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact hTR_v209_0
private theorem hPK_v209_0 : pluckerChunk 45 13 13 5 58 0 7 cML_v209 rIL_v209 54 40 31 0 0 = (49146, 437433) := by decide +kernel
private theorem hPK_v209_1 : pluckerChunk 45 13 13 5 58 0 7 cML_v209 rIL_v209 54 31 0 49146 437433 = (54628, 605457) := by decide +kernel
private theorem hPK_v209 : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk hMF_v209 hsB_v209 hML_v209 hRL_v209
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_v209_0]
  exact hPK_v209_1

theorem entry209_2601 : proved 2601 2750 sheet209 := by
  change skewCheck 2601 2750 319 0 ⟨33, 45, 13, 13, 5, 0, 78⟩ = true
  exact skewCheck_of_vals hTS_v209 hTR_v209 hPK_z209 hPK_v209 (by decide +kernel)


end Koala7039.Projection.Cases
