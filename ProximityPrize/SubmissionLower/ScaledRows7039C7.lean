import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet7 : Device := ⟨⟨115, 158, 44, 44, 15, 29, 361⟩, 25000000, 15⟩

private def cML_z7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 344, 360, 375, 389, 402, 414, 425, 435, 444, 452, 459, 465, 470, 474, 477, 479]
private def rIL_z7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452]
private theorem hMF_z7 : cFastB 44 44 15 202 44 44 = 480 := by decide +kernel
private theorem hsB_z7 : Nat.sqrt 480 = 21 := by decide +kernel
private theorem hML_z7 : buildCMid 44 44 15 202 (nmin (158 + 1) 44) 0 = cML_z7 := by decide +kernel
private theorem hRL_z7 : buildRInf 15 480 200 1 = rIL_z7 := by decide +kernel
private theorem hPK_z7_0 : pluckerChunk 158 44 44 15 202 15 21 cML_z7 rIL_z7 480 40 206 0 0 = (737411, 14103374) := by decide +kernel
private theorem hPK_z7_1 : pluckerChunk 158 44 44 15 202 15 21 cML_z7 rIL_z7 480 40 166 737411 14103374 = (2640968, 82938998) := by decide +kernel
private theorem hPK_z7_2 : pluckerChunk 158 44 44 15 202 15 21 cML_z7 rIL_z7 480 40 126 2640968 82938998 = (3798008, 169698278) := by decide +kernel
private theorem hPK_z7_3 : pluckerChunk 158 44 44 15 202 15 21 cML_z7 rIL_z7 480 40 86 3798008 169698278 = (4192268, 213743797) := by decide +kernel
private theorem hPK_z7_4 : pluckerChunk 158 44 44 15 202 15 21 cML_z7 rIL_z7 480 40 46 4192268 213743797 = (4196808, 214402512) := by decide +kernel
private theorem hPK_z7_5 : pluckerChunk 158 44 44 15 202 15 21 cML_z7 rIL_z7 480 40 6 4196808 214402512 = (4196808, 214402512) := by decide +kernel
private theorem hPK_z7_6 : pluckerChunk 158 44 44 15 202 15 21 cML_z7 rIL_z7 480 6 0 4196808 214402512 = (4196808, 214402512) := by decide +kernel
private theorem hPK_z7 : pluckerUGFast 158 44 44 15 202 15 = (4196808, 214402512) := by
  apply pluckerUGFast_of_chunk hMF_z7 hsB_z7 hML_z7 hRL_z7
  rw [show 44 + 202 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_0]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_1]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_2]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_3]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_4]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_5]
  exact hPK_z7_6
private def cML_v7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 344, 360, 375, 389, 402, 414, 425, 435, 444, 452, 459, 465, 470, 474, 477, 479]
private def rIL_v7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469]
private theorem hMF_v7 : cFastB 44 44 15 202 44 44 = 480 := by decide +kernel
private theorem hsB_v7 : Nat.sqrt 480 = 21 := by decide +kernel
private theorem hML_v7 : buildCMid 44 44 15 202 (nmin (158 + 1) 44) 0 = cML_v7 := by decide +kernel
private theorem hRL_v7 : buildRInf 29 480 200 1 = rIL_v7 := by decide +kernel
private theorem hTS_v7 : triStatsFast 158 44 44 15 = (65760, 5895320, 1800600) := by decide +kernel
private theorem hTR_v7_0 : triRankChunk 115 44 44 15 80 79 0 = 426855 := by decide +kernel
private theorem hTR_v7_1 : triRankChunk 115 44 44 15 79 0 426855 = 2228440 := by decide +kernel
private theorem hTR_v7 : triRankFastB 115 158 44 44 15 = 2228440 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_0]
  exact hTR_v7_1
private theorem hPK_v7_0 : pluckerChunk 158 44 44 15 202 29 21 cML_v7 rIL_v7 480 40 206 0 0 = (655091, 21704562) := by decide +kernel
private theorem hPK_v7_1 : pluckerChunk 158 44 44 15 202 29 21 cML_v7 rIL_v7 480 40 166 655091 21704562 = (2285786, 103774331) := by decide +kernel
private theorem hPK_v7_2 : pluckerChunk 158 44 44 15 202 29 21 cML_v7 rIL_v7 480 40 126 2285786 103774331 = (3166306, 182044211) := by decide +kernel
private theorem hPK_v7_3 : pluckerChunk 158 44 44 15 202 29 21 cML_v7 rIL_v7 480 40 86 3166306 182044211 = (3335322, 202779265) := by decide +kernel
private theorem hPK_v7_4 : pluckerChunk 158 44 44 15 202 29 21 cML_v7 rIL_v7 480 40 46 3335322 202779265 = (3335322, 202779265) := by decide +kernel
private theorem hPK_v7_5 : pluckerChunk 158 44 44 15 202 29 21 cML_v7 rIL_v7 480 40 6 3335322 202779265 = (3335322, 202779265) := by decide +kernel
private theorem hPK_v7_6 : pluckerChunk 158 44 44 15 202 29 21 cML_v7 rIL_v7 480 6 0 3335322 202779265 = (3335322, 202779265) := by decide +kernel
private theorem hPK_v7 : pluckerUGFast 158 44 44 15 202 29 = (3335322, 202779265) := by
  apply pluckerUGFast_of_chunk hMF_v7 hsB_v7 hML_v7 hRL_v7
  rw [show 44 + 202 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_0]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_1]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_2]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_3]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_4]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_5]
  exact hPK_v7_6

theorem entry7_2901 : proved 2901 3200 sheet7 := by
  change skewCheck 2901 3200 25000000 15 ⟨115, 158, 44, 44, 15, 29, 361⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)

def sheet35 : Device := ⟨⟨81, 111, 32, 32, 13, 22, 664⟩, 269, 2⟩

private def cML_z35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_z35 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263]
private theorem hMF_z35 : cFastB 32 32 13 143 32 32 = 280 := by decide +kernel
private theorem hsB_z35 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_z35 : buildCMid 32 32 13 143 (nmin (111 + 1) 32) 0 = cML_z35 := by decide +kernel
private theorem hRL_z35 : buildRInf 2 280 200 1 = rIL_z35 := by decide +kernel
private theorem hPK_z35_0 : pluckerChunk 111 32 32 13 143 2 16 cML_z35 rIL_z35 280 40 135 0 0 = (492413, 3270148) := by decide +kernel
private theorem hPK_z35_1 : pluckerChunk 111 32 32 13 143 2 16 cML_z35 rIL_z35 280 40 95 492413 3270148 = (1242743, 23627246) := by decide +kernel
private theorem hPK_z35_2 : pluckerChunk 111 32 32 13 143 2 16 cML_z35 rIL_z35 280 40 55 1242743 23627246 = (1548888, 43159406) := by decide +kernel
private theorem hPK_z35_3 : pluckerChunk 111 32 32 13 143 2 16 cML_z35 rIL_z35 280 40 15 1548888 43159406 = (1563201, 44497651) := by decide +kernel
private theorem hPK_z35_4 : pluckerChunk 111 32 32 13 143 2 16 cML_z35 rIL_z35 280 15 0 1563201 44497651 = (1563201, 44497651) := by decide +kernel
private theorem hPK_z35 : pluckerUGFast 111 32 32 13 143 2 = (1563201, 44497651) := by
  apply pluckerUGFast_of_chunk hMF_z35 hsB_z35 hML_z35 hRL_z35
  rw [show 32 + 143 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_z35_0]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_z35_1]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_z35_2]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_z35_3]
  exact hPK_z35_4
private def cML_v35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_v35 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem hMF_v35 : cFastB 32 32 13 143 32 32 = 280 := by decide +kernel
private theorem hsB_v35 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_v35 : buildCMid 32 32 13 143 (nmin (111 + 1) 32) 0 = cML_v35 := by decide +kernel
private theorem hRL_v35 : buildRInf 22 280 200 1 = rIL_v35 := by decide +kernel
private theorem hTS_v35 : triStatsFast 111 32 32 13 = (26880, 1699950, 547260) := by decide +kernel
private theorem hTR_v35_0 : triRankChunk 81 32 32 13 80 32 0 = 376634 := by decide +kernel
private theorem hTR_v35_1 : triRankChunk 81 32 32 13 32 0 376634 = 641164 := by decide +kernel
private theorem hTR_v35 : triRankFastB 81 111 32 32 13 = 641164 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_v35_0]
  exact hTR_v35_1
private theorem hPK_v35_0 : pluckerChunk 111 32 32 13 143 22 16 cML_v35 rIL_v35 280 40 135 0 0 = (381560, 10405514) := by decide +kernel
private theorem hPK_v35_1 : pluckerChunk 111 32 32 13 143 22 16 cML_v35 rIL_v35 280 40 95 381560 10405514 = (850560, 34456514) := by decide +kernel
private theorem hPK_v35_2 : pluckerChunk 111 32 32 13 143 22 16 cML_v35 rIL_v35 280 40 55 850560 34456514 = (920445, 40270701) := by decide +kernel
private theorem hPK_v35_3 : pluckerChunk 111 32 32 13 143 22 16 cML_v35 rIL_v35 280 40 15 920445 40270701 = (920445, 40270701) := by decide +kernel
private theorem hPK_v35_4 : pluckerChunk 111 32 32 13 143 22 16 cML_v35 rIL_v35 280 15 0 920445 40270701 = (920445, 40270701) := by decide +kernel
private theorem hPK_v35 : pluckerUGFast 111 32 32 13 143 22 = (920445, 40270701) := by
  apply pluckerUGFast_of_chunk hMF_v35 hsB_v35 hML_v35 hRL_v35
  rw [show 32 + 143 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_v35_0]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_v35_1]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_v35_2]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_v35_3]
  exact hPK_v35_4

theorem entry35_2031 : proved 2031 2340 sheet35 := by
  change skewCheck 2031 2340 269 2 ⟨81, 111, 32, 32, 13, 22, 664⟩ = true
  exact skewCheck_of_vals hTS_v35 hTR_v35 hPK_z35 hPK_v35 (by decide +kernel)

def sheet63 : Device := ⟨⟨74, 101, 31, 31, 13, 10, 98⟩, 279, 1⟩

private def cML_z63 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_z63 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem hMF_z63 : cFastB 31 31 13 132 31 31 = 266 := by decide +kernel
private theorem hsB_z63 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem hML_z63 : buildCMid 31 31 13 132 (nmin (101 + 1) 31) 0 = cML_z63 := by decide +kernel
private theorem hRL_z63 : buildRInf 1 266 200 1 = rIL_z63 := by decide +kernel
private theorem hPK_z63_0 : pluckerChunk 101 31 31 13 132 1 16 cML_z63 rIL_z63 266 40 123 0 0 = (436234, 2462535) := by decide +kernel
private theorem hPK_z63_1 : pluckerChunk 101 31 31 13 132 1 16 cML_z63 rIL_z63 266 40 83 436234 2462535 = (1061615, 18455467) := by decide +kernel
private theorem hPK_z63_2 : pluckerChunk 101 31 31 13 132 1 16 cML_z63 rIL_z63 266 40 43 1061615 18455467 = (1270010, 31119945) := by decide +kernel
private theorem hPK_z63_3 : pluckerChunk 101 31 31 13 132 1 16 cML_z63 rIL_z63 266 40 3 1270010 31119945 = (1272385, 31334828) := by decide +kernel
private theorem hPK_z63_4 : pluckerChunk 101 31 31 13 132 1 16 cML_z63 rIL_z63 266 3 0 1272385 31334828 = (1272385, 31334828) := by decide +kernel
private theorem hPK_z63 : pluckerUGFast 101 31 31 13 132 1 = (1272385, 31334828) := by
  apply pluckerUGFast_of_chunk hMF_z63 hsB_z63 hML_z63 hRL_z63
  rw [show 31 + 132 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_z63_0]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_z63_1]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_z63_2]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_z63_3]
  exact hPK_z63_4
private def cML_v63 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_v63 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255]
private theorem hMF_v63 : cFastB 31 31 13 132 31 31 = 266 := by decide +kernel
private theorem hsB_v63 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem hML_v63 : buildCMid 31 31 13 132 (nmin (101 + 1) 31) 0 = cML_v63 := by decide +kernel
private theorem hRL_v63 : buildRInf 10 266 200 1 = rIL_v63 := by decide +kernel
private theorem hTS_v63 : triStatsFast 101 31 31 13 = (23009, 1334123, 454538) := by decide +kernel
private theorem hTR_v63_0 : triRankChunk 74 31 31 13 80 22 0 = 388353 := by decide +kernel
private theorem hTR_v63_1 : triRankChunk 74 31 31 13 22 0 388353 = 499146 := by decide +kernel
private theorem hTR_v63 : triRankFastB 74 101 31 31 13 = 499146 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_v63_0]
  exact hTR_v63_1
private theorem hPK_v63_0 : pluckerChunk 101 31 31 13 132 10 16 cML_v63 rIL_v63 266 40 123 0 0 = (384706, 5918335) := by decide +kernel
private theorem hPK_v63_1 : pluckerChunk 101 31 31 13 132 10 16 cML_v63 rIL_v63 266 40 83 384706 5918335 = (853066, 24514155) := by decide +kernel
private theorem hPK_v63_2 : pluckerChunk 101 31 31 13 132 10 16 cML_v63 rIL_v63 266 40 43 853066 24514155 = (932982, 30265888) := by decide +kernel
private theorem hPK_v63_3 : pluckerChunk 101 31 31 13 132 10 16 cML_v63 rIL_v63 266 40 3 932982 30265888 = (932982, 30265888) := by decide +kernel
private theorem hPK_v63_4 : pluckerChunk 101 31 31 13 132 10 16 cML_v63 rIL_v63 266 3 0 932982 30265888 = (932982, 30265888) := by decide +kernel
private theorem hPK_v63 : pluckerUGFast 101 31 31 13 132 10 = (932982, 30265888) := by
  apply pluckerUGFast_of_chunk hMF_v63 hsB_v63 hML_v63 hRL_v63
  rw [show 31 + 132 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_v63_0]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_v63_1]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_v63_2]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_v63_3]
  exact hPK_v63_4

theorem entry63_2031 : proved 2031 2340 sheet63 := by
  change skewCheck 2031 2340 279 1 ⟨74, 101, 31, 31, 13, 10, 98⟩ = true
  exact skewCheck_of_vals hTS_v63 hTR_v63 hPK_z63 hPK_v63 (by decide +kernel)

def sheet91 : Device := ⟨⟨63, 86, 25, 25, 10, 17, 101⟩, 319, 0⟩

private def cML_z91 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_z91 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169]
private theorem hMF_z91 : cFastB 25 25 10 111 25 25 = 176 := by decide +kernel
private theorem hsB_z91 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem hML_z91 : buildCMid 25 25 10 111 (nmin (86 + 1) 25) 0 = cML_z91 := by decide +kernel
private theorem hRL_z91 : buildRInf 0 176 200 1 = rIL_z91 := by decide +kernel
private theorem hPK_z91_0 : pluckerChunk 86 25 25 10 111 0 13 cML_z91 rIL_z91 176 40 96 0 0 = (293324, 1617390) := by decide +kernel
private theorem hPK_z91_1 : pluckerChunk 86 25 25 10 111 0 13 cML_z91 rIL_z91 176 40 56 293324 1617390 = (593712, 10224852) := by decide +kernel
private theorem hPK_z91_2 : pluckerChunk 86 25 25 10 111 0 13 cML_z91 rIL_z91 176 40 16 593712 10224852 = (642515, 13157639) := by decide +kernel
private theorem hPK_z91_3 : pluckerChunk 86 25 25 10 111 0 13 cML_z91 rIL_z91 176 16 0 642515 13157639 = (642515, 13157639) := by decide +kernel
private theorem hPK_z91 : pluckerUGFast 86 25 25 10 111 0 = (642515, 13157639) := by
  apply pluckerUGFast_of_chunk hMF_z91 hsB_z91 hML_z91 hRL_z91
  rw [show 25 + 111 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_z91_0]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_z91_1]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_z91_2]
  exact hPK_z91_3
private def cML_v91 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_v91 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem hMF_v91 : cFastB 25 25 10 111 25 25 = 176 := by decide +kernel
private theorem hsB_v91 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem hML_v91 : buildCMid 25 25 10 111 (nmin (86 + 1) 25) 0 = cML_v91 := by decide +kernel
private theorem hRL_v91 : buildRInf 17 176 200 1 = rIL_v91 := by decide +kernel
private theorem hTS_v91 : triStatsFast 86 25 25 10 = (13112, 643016, 207570) := by decide +kernel
private theorem hTR_v91_0 : triRankChunk 63 25 25 10 80 7 0 = 240011 := by decide +kernel
private theorem hTR_v91_1 : triRankChunk 63 25 25 10 7 0 240011 = 244925 := by decide +kernel
private theorem hTR_v91 : triRankFastB 63 86 25 25 10 = 244925 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_v91_0]
  exact hTR_v91_1
private theorem hPK_v91_0 : pluckerChunk 86 25 25 10 111 17 13 cML_v91 rIL_v91 176 40 96 0 0 = (213119, 5179198) := by decide +kernel
private theorem hPK_v91_1 : pluckerChunk 86 25 25 10 111 17 13 cML_v91 rIL_v91 176 40 56 213119 5179198 = (349234, 11843637) := by decide +kernel
private theorem hPK_v91_2 : pluckerChunk 86 25 25 10 111 17 13 cML_v91 rIL_v91 176 40 16 349234 11843637 = (349515, 11866227) := by decide +kernel
private theorem hPK_v91_3 : pluckerChunk 86 25 25 10 111 17 13 cML_v91 rIL_v91 176 16 0 349515 11866227 = (349515, 11866227) := by decide +kernel
private theorem hPK_v91 : pluckerUGFast 86 25 25 10 111 17 = (349515, 11866227) := by
  apply pluckerUGFast_of_chunk hMF_v91 hsB_v91 hML_v91 hRL_v91
  rw [show 25 + 111 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_v91_0]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_v91_1]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_v91_2]
  exact hPK_v91_3

theorem entry91_3201 : proved 3201 3429 sheet91 := by
  change skewCheck 3201 3429 319 0 ⟨63, 86, 25, 25, 10, 17, 101⟩ = true
  exact skewCheck_of_vals hTS_v91 hTR_v91 hPK_z91 hPK_v91 (by decide +kernel)

def sheet119 : Device := ⟨⟨56, 77, 21, 21, 6, 2, 164⟩, 8500000, 6⟩

private def cML_z119 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 91, 97, 102, 106, 109, 111]
private def rIL_z119 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106]
private theorem hMF_z119 : cFastB 21 21 6 98 21 21 = 112 := by decide +kernel
private theorem hsB_z119 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem hML_z119 : buildCMid 21 21 6 98 (nmin (77 + 1) 21) 0 = cML_z119 := by decide +kernel
private theorem hRL_z119 : buildRInf 6 112 200 1 = rIL_z119 := by decide +kernel
private theorem hPK_z119_0 : pluckerChunk 77 21 21 6 98 6 10 cML_z119 rIL_z119 112 40 79 0 0 = (159761, 2365969) := by decide +kernel
private theorem hPK_z119_1 : pluckerChunk 77 21 21 6 98 6 10 cML_z119 rIL_z119 112 40 39 159761 2365969 = (247530, 6020145) := by decide +kernel
private theorem hPK_z119_2 : pluckerChunk 77 21 21 6 98 6 10 cML_z119 rIL_z119 112 39 0 247530 6020145 = (247716, 6033578) := by decide +kernel
private theorem hPK_z119 : pluckerUGFast 77 21 21 6 98 6 = (247716, 6033578) := by
  apply pluckerUGFast_of_chunk hMF_z119 hsB_z119 hML_z119 hRL_z119
  rw [show 21 + 98 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_z119_0]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z119_1]
  exact hPK_z119_2
private def cML_v119 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 91, 97, 102, 106, 109, 111]
private def rIL_v119 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem hMF_v119 : cFastB 21 21 6 98 21 21 = 112 := by decide +kernel
private theorem hsB_v119 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem hML_v119 : buildCMid 21 21 6 98 (nmin (77 + 1) 21) 0 = cML_v119 := by decide +kernel
private theorem hRL_v119 : buildRInf 2 112 200 1 = rIL_v119 := by decide +kernel
private theorem hTS_v119 : triStatsFast 77 21 21 6 = (7560, 329336, 95452) := by decide +kernel
private theorem hTR_v119_0 : triRankChunk 56 21 21 6 78 0 0 = 126252 := by decide +kernel
private theorem hTR_v119 : triRankFastB 56 77 21 21 6 = 126252 := by
  apply triRankFastB_of_chunk
  exact hTR_v119_0
private theorem hPK_v119_0 : pluckerChunk 77 21 21 6 98 2 10 cML_v119 rIL_v119 112 40 79 0 0 = (175081, 1745050) := by decide +kernel
private theorem hPK_v119_1 : pluckerChunk 77 21 21 6 98 2 10 cML_v119 rIL_v119 112 40 39 175081 1745050 = (289479, 5963750) := by decide +kernel
private theorem hPK_v119_2 : pluckerChunk 77 21 21 6 98 2 10 cML_v119 rIL_v119 112 39 0 289479 5963750 = (292205, 6143435) := by decide +kernel
private theorem hPK_v119 : pluckerUGFast 77 21 21 6 98 2 = (292205, 6143435) := by
  apply pluckerUGFast_of_chunk hMF_v119 hsB_v119 hML_v119 hRL_v119
  rw [show 21 + 98 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_v119_0]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v119_1]
  exact hPK_v119_2

theorem entry119_2751 : proved 2751 2900 sheet119 := by
  change skewCheck 2751 2900 8500000 6 ⟨56, 77, 21, 21, 6, 2, 164⟩ = true
  exact skewCheck_of_vals hTS_v119 hTR_v119 hPK_z119 hPK_v119 (by decide +kernel)

def sheet147 : Device := ⟨⟨47, 64, 19, 19, 7, 4, 78⟩, 319, 0⟩

private def cML_z147 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_z147 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100]
private theorem hMF_z147 : cFastB 19 19 7 83 19 19 = 104 := by decide +kernel
private theorem hsB_z147 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem hML_z147 : buildCMid 19 19 7 83 (nmin (64 + 1) 19) 0 = cML_z147 := by decide +kernel
private theorem hRL_z147 : buildRInf 0 104 200 1 = rIL_z147 := by decide +kernel
private theorem hPK_z147_0 : pluckerChunk 64 19 19 7 83 0 10 cML_z147 rIL_z147 104 40 62 0 0 = (139813, 1010700) := by decide +kernel
private theorem hPK_z147_1 : pluckerChunk 64 19 19 7 83 0 10 cML_z147 rIL_z147 104 40 22 139813 1010700 = (210689, 3233468) := by decide +kernel
private theorem hPK_z147_2 : pluckerChunk 64 19 19 7 83 0 10 cML_z147 rIL_z147 104 22 0 210689 3233468 = (210752, 3237297) := by decide +kernel
private theorem hPK_z147 : pluckerUGFast 64 19 19 7 83 0 = (210752, 3237297) := by
  apply pluckerUGFast_of_chunk hMF_z147 hsB_z147 hML_z147 hRL_z147
  rw [show 19 + 83 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_z147_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_z147_1]
  exact hPK_z147_2
private def cML_v147 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_v147 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102]
private theorem hMF_v147 : cFastB 19 19 7 83 19 19 = 104 := by decide +kernel
private theorem hsB_v147 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem hML_v147 : buildCMid 19 19 7 83 (nmin (64 + 1) 19) 0 = cML_v147 := by decide +kernel
private theorem hRL_v147 : buildRInf 4 104 200 1 = rIL_v147 := by decide +kernel
private theorem hTS_v147 : triStatsFast 64 19 19 7 = (5772, 211120, 68372) := by decide +kernel
private theorem hTR_v147_0 : triRankChunk 47 19 19 7 65 0 0 = 80835 := by decide +kernel
private theorem hTR_v147 : triRankFastB 47 64 19 19 7 = 80835 := by
  apply triRankFastB_of_chunk
  exact hTR_v147_0
private theorem hPK_v147_0 : pluckerChunk 64 19 19 7 83 4 10 cML_v147 rIL_v147 104 40 62 0 0 = (122287, 1564506) := by decide +kernel
private theorem hPK_v147_1 : pluckerChunk 64 19 19 7 83 4 10 cML_v147 rIL_v147 104 40 22 122287 1564506 = (165906, 3171400) := by decide +kernel
private theorem hPK_v147_2 : pluckerChunk 64 19 19 7 83 4 10 cML_v147 rIL_v147 104 22 0 165906 3171400 = (165906, 3171400) := by decide +kernel
private theorem hPK_v147 : pluckerUGFast 64 19 19 7 83 4 = (165906, 3171400) := by
  apply pluckerUGFast_of_chunk hMF_v147 hsB_v147 hML_v147 hRL_v147
  rw [show 19 + 83 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_v147_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_v147_1]
  exact hPK_v147_2

theorem entry147_2601 : proved 2601 2750 sheet147 := by
  change skewCheck 2601 2750 319 0 ⟨47, 64, 19, 19, 7, 4, 78⟩ = true
  exact skewCheck_of_vals hTS_v147 hTR_v147 hPK_z147 hPK_v147 (by decide +kernel)

def sheet175 : Device := ⟨⟨40, 55, 16, 16, 6, 0, 138⟩, 229, 0⟩

private def cML_z175 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_z175 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem hMF_z175 : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem hsB_z175 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem hML_z175 : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_z175 := by decide +kernel
private theorem hRL_z175 : buildRInf 0 77 200 1 = rIL_z175 := by decide +kernel
private theorem hPK_z175_0 : pluckerChunk 55 16 16 6 71 0 8 cML_z175 rIL_z175 77 40 47 0 0 = (89603, 733096) := by decide +kernel
private theorem hPK_z175_1 : pluckerChunk 55 16 16 6 71 0 8 cML_z175 rIL_z175 77 40 7 89603 733096 = (115747, 1547490) := by decide +kernel
private theorem hPK_z175_2 : pluckerChunk 55 16 16 6 71 0 8 cML_z175 rIL_z175 77 7 0 115747 1547490 = (115747, 1547490) := by decide +kernel
private theorem hPK_z175 : pluckerUGFast 55 16 16 6 71 0 = (115747, 1547490) := by
  apply pluckerUGFast_of_chunk hMF_z175 hsB_z175 hML_z175 hRL_z175
  rw [show 16 + 71 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_z175_0]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_z175_1]
  exact hPK_z175_2
private def cML_v175 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_v175 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem hMF_v175 : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem hsB_v175 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem hML_v175 : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_v175 := by decide +kernel
private theorem hRL_v175 : buildRInf 0 77 200 1 = rIL_v175 := by decide +kernel
private theorem hTS_v175 : triStatsFast 55 16 16 6 = (3696, 115885, 36890) := by decide +kernel
private theorem hTR_v175_0 : triRankChunk 40 16 16 6 56 0 0 = 43771 := by decide +kernel
private theorem hTR_v175 : triRankFastB 40 55 16 16 6 = 43771 := by
  apply triRankFastB_of_chunk
  exact hTR_v175_0
private theorem hPK_v175_0 : pluckerChunk 55 16 16 6 71 0 8 cML_v175 rIL_v175 77 40 47 0 0 = (89603, 733096) := by decide +kernel
private theorem hPK_v175_1 : pluckerChunk 55 16 16 6 71 0 8 cML_v175 rIL_v175 77 40 7 89603 733096 = (115747, 1547490) := by decide +kernel
private theorem hPK_v175_2 : pluckerChunk 55 16 16 6 71 0 8 cML_v175 rIL_v175 77 7 0 115747 1547490 = (115747, 1547490) := by decide +kernel
private theorem hPK_v175 : pluckerUGFast 55 16 16 6 71 0 = (115747, 1547490) := by
  apply pluckerUGFast_of_chunk hMF_v175 hsB_v175 hML_v175 hRL_v175
  rw [show 16 + 71 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_v175_0]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_v175_1]
  exact hPK_v175_2

theorem entry175_2031 : proved 2031 2340 sheet175 := by
  change skewCheck 2031 2340 229 0 ⟨40, 55, 16, 16, 6, 0, 138⟩ = true
  exact skewCheck_of_vals hTS_v175 hTR_v175 hPK_z175 hPK_v175 (by decide +kernel)

def sheet203 : Device := ⟨⟨34, 47, 13, 13, 5, 1, 110⟩, 139, 0⟩

private def cML_z203 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_z203 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_z203 : cFastB 13 13 5 60 13 13 = 54 := by decide +kernel
private theorem hsB_z203 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_z203 : buildCMid 13 13 5 60 (nmin (47 + 1) 13) 0 = cML_z203 := by decide +kernel
private theorem hRL_z203 : buildRInf 0 54 200 1 = rIL_z203 := by decide +kernel
private theorem hPK_z203_0 : pluckerChunk 47 13 13 5 60 0 7 cML_z203 rIL_z203 54 40 33 0 0 = (52564, 475187) := by decide +kernel
private theorem hPK_z203_1 : pluckerChunk 47 13 13 5 60 0 7 cML_z203 rIL_z203 54 33 0 52564 475187 = (59648, 696734) := by decide +kernel
private theorem hPK_z203 : pluckerUGFast 47 13 13 5 60 0 = (59648, 696734) := by
  apply pluckerUGFast_of_chunk hMF_z203 hsB_z203 hML_z203 hRL_z203
  rw [show 13 + 60 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_z203_0]
  exact hPK_z203_1
private def cML_v203 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_v203 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_v203 : cFastB 13 13 5 60 13 13 = 54 := by decide +kernel
private theorem hsB_v203 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_v203 : buildCMid 13 13 5 60 (nmin (47 + 1) 13) 0 = cML_v203 := by decide +kernel
private theorem hRL_v203 : buildRInf 1 54 200 1 = rIL_v203 := by decide +kernel
private theorem hTS_v203 : triStatsFast 47 13 13 5 = (2241, 59688, 18199) := by decide +kernel
private theorem hTR_v203_0 : triRankChunk 34 13 13 5 48 0 0 = 22665 := by decide +kernel
private theorem hTR_v203 : triRankFastB 34 47 13 13 5 = 22665 := by
  apply triRankFastB_of_chunk
  exact hTR_v203_0
private theorem hPK_v203_0 : pluckerChunk 47 13 13 5 60 1 7 cML_v203 rIL_v203 54 40 33 0 0 = (49296, 522131) := by decide +kernel
private theorem hPK_v203_1 : pluckerChunk 47 13 13 5 60 1 7 cML_v203 rIL_v203 54 33 0 49296 522131 = (54489, 693045) := by decide +kernel
private theorem hPK_v203 : pluckerUGFast 47 13 13 5 60 1 = (54489, 693045) := by
  apply pluckerUGFast_of_chunk hMF_v203 hsB_v203 hML_v203 hRL_v203
  rw [show 13 + 60 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_v203_0]
  exact hPK_v203_1

theorem entry203_2901 : proved 2901 3200 sheet203 := by
  change skewCheck 2901 3200 139 0 ⟨34, 47, 13, 13, 5, 1, 110⟩ = true
  exact skewCheck_of_vals hTS_v203 hTR_v203 hPK_z203 hPK_v203 (by decide +kernel)

def sheet231 : Device := ⟨⟨27, 37, 10, 10, 4, 0, 108⟩, 139, 0⟩

private def cML_z231 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 29, 32, 34]
private def rIL_z231 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem hMF_z231 : cFastB 10 10 4 47 10 10 = 35 := by decide +kernel
private theorem hsB_z231 : Nat.sqrt 35 = 5 := by decide +kernel
private theorem hML_z231 : buildCMid 10 10 4 47 (nmin (37 + 1) 10) 0 = cML_z231 := by decide +kernel
private theorem hRL_z231 : buildRInf 0 35 200 1 = rIL_z231 := by decide +kernel
private theorem hPK_z231_0 : pluckerChunk 37 10 10 4 47 0 5 cML_z231 rIL_z231 35 40 17 0 0 = (23754, 214613) := by decide +kernel
private theorem hPK_z231_1 : pluckerChunk 37 10 10 4 47 0 5 cML_z231 rIL_z231 35 17 0 23754 214613 = (24150, 226866) := by decide +kernel
private theorem hPK_z231 : pluckerUGFast 37 10 10 4 47 0 = (24150, 226866) := by
  apply pluckerUGFast_of_chunk hMF_z231 hsB_z231 hML_z231 hRL_z231
  rw [show 10 + 47 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_z231_0]
  exact hPK_z231_1
private def cML_v231 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 29, 32, 34]
private def rIL_v231 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem hMF_v231 : cFastB 10 10 4 47 10 10 = 35 := by decide +kernel
private theorem hsB_v231 : Nat.sqrt 35 = 5 := by decide +kernel
private theorem hML_v231 : buildCMid 10 10 4 47 (nmin (37 + 1) 10) 0 = cML_v231 := by decide +kernel
private theorem hRL_v231 : buildRInf 0 35 200 1 = rIL_v231 := by decide +kernel
private theorem hTS_v231 : triStatsFast 37 10 10 4 = (1155, 24150, 7215) := by decide +kernel
private theorem hTR_v231_0 : triRankChunk 27 10 10 4 38 0 0 = 9470 := by decide +kernel
private theorem hTR_v231 : triRankFastB 27 37 10 10 4 = 9470 := by
  apply triRankFastB_of_chunk
  exact hTR_v231_0
private theorem hPK_v231_0 : pluckerChunk 37 10 10 4 47 0 5 cML_v231 rIL_v231 35 40 17 0 0 = (23754, 214613) := by decide +kernel
private theorem hPK_v231_1 : pluckerChunk 37 10 10 4 47 0 5 cML_v231 rIL_v231 35 17 0 23754 214613 = (24150, 226866) := by decide +kernel
private theorem hPK_v231 : pluckerUGFast 37 10 10 4 47 0 = (24150, 226866) := by
  apply pluckerUGFast_of_chunk hMF_v231 hsB_v231 hML_v231 hRL_v231
  rw [show 10 + 47 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_v231_0]
  exact hPK_v231_1

theorem entry231_3201 : proved 3201 3429 sheet231 := by
  change skewCheck 3201 3429 139 0 ⟨27, 37, 10, 10, 4, 0, 108⟩ = true
  exact skewCheck_of_vals hTS_v231 hTR_v231 hPK_z231 hPK_v231 (by decide +kernel)


end Koala7039.Projection.Cases
