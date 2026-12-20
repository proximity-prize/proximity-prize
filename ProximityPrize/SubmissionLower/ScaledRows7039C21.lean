import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet21 : Device := ⟨⟨104, 142, 42, 42, 15, 14, 149⟩, 8500000, 15⟩

private def cML_z21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 343, 357, 370, 382, 393, 403, 412, 420, 427, 433, 438, 442, 445, 447]
private def rIL_z21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424]
private theorem hMF_z21 : cFastB 42 42 15 184 42 42 = 448 := by decide +kernel
private theorem hsB_z21 : Nat.sqrt 448 = 21 := by decide +kernel
private theorem hML_z21 : buildCMid 42 42 15 184 (nmin (142 + 1) 42) 0 = cML_z21 := by decide +kernel
private theorem hRL_z21 : buildRInf 15 448 200 1 = rIL_z21 := by decide +kernel
private theorem hPK_z21_0 : pluckerChunk 142 42 42 15 184 15 21 cML_z21 rIL_z21 448 40 186 0 0 = (643331, 12308990) := by decide +kernel
private theorem hPK_z21_1 : pluckerChunk 142 42 42 15 184 15 21 cML_z21 rIL_z21 448 40 146 643331 12308990 = (2135721, 67928607) := by decide +kernel
private theorem hPK_z21_2 : pluckerChunk 142 42 42 15 184 15 21 cML_z21 rIL_z21 448 40 106 2135721 67928607 = (2917241, 127241887) := by decide +kernel
private theorem hPK_z21_3 : pluckerChunk 142 42 42 15 184 15 21 cML_z21 rIL_z21 448 40 66 2917241 127241887 = (3050445, 141768969) := by decide +kernel
private theorem hPK_z21_4 : pluckerChunk 142 42 42 15 184 15 21 cML_z21 rIL_z21 448 40 26 3050445 141768969 = (3050445, 141768969) := by decide +kernel
private theorem hPK_z21_5 : pluckerChunk 142 42 42 15 184 15 21 cML_z21 rIL_z21 448 26 0 3050445 141768969 = (3050445, 141768969) := by decide +kernel
private theorem hPK_z21 : pluckerUGFast 142 42 42 15 184 15 = (3050445, 141768969) := by
  apply pluckerUGFast_of_chunk hMF_z21 hsB_z21 hML_z21 hRL_z21
  rw [show 42 + 184 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_z21_0]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_z21_1]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_z21_2]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_z21_3]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_z21_4]
  exact hPK_z21_5
private def cML_v21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 343, 357, 370, 382, 393, 403, 412, 420, 427, 433, 438, 442, 445, 447]
private def rIL_v21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441]
private theorem hMF_v21 : cFastB 42 42 15 184 42 42 = 448 := by decide +kernel
private theorem hsB_v21 : Nat.sqrt 448 = 21 := by decide +kernel
private theorem hML_v21 : buildCMid 42 42 15 184 (nmin (142 + 1) 42) 0 = cML_v21 := by decide +kernel
private theorem hRL_v21 : buildRInf 14 448 200 1 = rIL_v21 := by decide +kernel
private theorem hTS_v21 : triStatsFast 142 42 42 15 = (54656, 4435088, 1435984) := by decide +kernel
private theorem hTR_v21_0 : triRankChunk 104 42 42 15 80 63 0 = 476822 := by decide +kernel
private theorem hTR_v21_1 : triRankChunk 104 42 42 15 63 0 476822 = 1672198 := by decide +kernel
private theorem hTR_v21 : triRankFastB 104 142 42 42 15 = 1672198 := by
  apply triRankFastB_of_chunk
  rw [show 142 + 1 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_v21_0]
  exact hTR_v21_1
private theorem hPK_v21_0 : pluckerChunk 142 42 42 15 184 14 21 cML_v21 rIL_v21 448 40 186 0 0 = (649211, 11771928) := by decide +kernel
private theorem hPK_v21_1 : pluckerChunk 142 42 42 15 184 14 21 cML_v21 rIL_v21 448 40 146 649211 11771928 = (2161543, 66472763) := by decide +kernel
private theorem hPK_v21_2 : pluckerChunk 142 42 42 15 184 14 21 cML_v21 rIL_v21 448 40 106 2161543 66472763 = (2963463, 126457163) := by decide +kernel
private theorem hPK_v21_3 : pluckerChunk 142 42 42 15 184 14 21 cML_v21 rIL_v21 448 40 66 2963463 126457163 = (3109357, 142238930) := by decide +kernel
private theorem hPK_v21_4 : pluckerChunk 142 42 42 15 184 14 21 cML_v21 rIL_v21 448 40 26 3109357 142238930 = (3109357, 142238930) := by decide +kernel
private theorem hPK_v21_5 : pluckerChunk 142 42 42 15 184 14 21 cML_v21 rIL_v21 448 26 0 3109357 142238930 = (3109357, 142238930) := by decide +kernel
private theorem hPK_v21 : pluckerUGFast 142 42 42 15 184 14 = (3109357, 142238930) := by
  apply pluckerUGFast_of_chunk hMF_v21 hsB_v21 hML_v21 hRL_v21
  rw [show 42 + 184 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_v21_0]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_v21_1]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_v21_2]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_v21_3]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_v21_4]
  exact hPK_v21_5

theorem entry21_2751 : proved 2751 2900 sheet21 := by
  change skewCheck 2751 2900 8500000 15 ⟨104, 142, 42, 42, 15, 14, 149⟩ = true
  exact skewCheck_of_vals hTS_v21 hTR_v21 hPK_z21 hPK_v21 (by decide +kernel)

def sheet49 : Device := ⟨⟨77, 105, 31, 31, 12, 21, 254⟩, 269, 2⟩

private def cML_z49 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_z49 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247]
private theorem hMF_z49 : cFastB 31 31 12 136 31 31 = 260 := by decide +kernel
private theorem hsB_z49 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem hML_z49 : buildCMid 31 31 12 136 (nmin (105 + 1) 31) 0 = cML_z49 := by decide +kernel
private theorem hRL_z49 : buildRInf 2 260 200 1 = rIL_z49 := by decide +kernel
private theorem hPK_z49_0 : pluckerChunk 105 31 31 12 136 2 16 cML_z49 rIL_z49 260 40 127 0 0 = (445046, 3047002) := by decide +kernel
private theorem hPK_z49_1 : pluckerChunk 105 31 31 12 136 2 16 cML_z49 rIL_z49 260 40 87 445046 3047002 = (1072206, 20657819) := by decide +kernel
private theorem hPK_z49_2 : pluckerChunk 105 31 31 12 136 2 16 cML_z49 rIL_z49 260 40 47 1072206 20657819 = (1288766, 34473652) := by decide +kernel
private theorem hPK_z49_3 : pluckerChunk 105 31 31 12 136 2 16 cML_z49 rIL_z49 260 40 7 1288766 34473652 = (1291921, 34768914) := by decide +kernel
private theorem hPK_z49_4 : pluckerChunk 105 31 31 12 136 2 16 cML_z49 rIL_z49 260 7 0 1291921 34768914 = (1291921, 34768914) := by decide +kernel
private theorem hPK_z49 : pluckerUGFast 105 31 31 12 136 2 = (1291921, 34768914) := by
  apply pluckerUGFast_of_chunk hMF_z49 hsB_z49 hML_z49 hRL_z49
  rw [show 31 + 136 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_z49_0]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_z49_1]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_z49_2]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_z49_3]
  exact hPK_z49_4
private def cML_v49 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_v49 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem hMF_v49 : cFastB 31 31 12 136 31 31 = 260 := by decide +kernel
private theorem hsB_v49 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem hML_v49 : buildCMid 31 31 12 136 (nmin (105 + 1) 31) 0 = cML_v49 := by decide +kernel
private theorem hRL_v49 : buildRInf 21 260 200 1 = rIL_v49 := by decide +kernel
private theorem hTS_v49 : triStatsFast 105 31 31 12 = (23530, 1411540, 460668) := by decide +kernel
private theorem hTR_v49_0 : triRankChunk 77 31 31 12 80 26 0 = 372490 := by decide +kernel
private theorem hTR_v49_1 : triRankChunk 77 31 31 12 26 0 372490 = 535310 := by decide +kernel
private theorem hTR_v49 : triRankFastB 77 105 31 31 12 = 535310 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_v49_0]
  exact hTR_v49_1
private theorem hPK_v49_0 : pluckerChunk 105 31 31 12 136 21 16 cML_v49 rIL_v49 260 40 127 0 0 = (342499, 9099383) := by decide +kernel
private theorem hPK_v49_1 : pluckerChunk 105 31 31 12 136 21 16 cML_v49 rIL_v49 260 40 87 342499 9099383 = (721139, 28338423) := by decide +kernel
private theorem hPK_v49_2 : pluckerChunk 105 31 31 12 136 21 16 cML_v49 rIL_v49 260 40 47 721139 28338423 = (758632, 31403293) := by decide +kernel
private theorem hPK_v49_3 : pluckerChunk 105 31 31 12 136 21 16 cML_v49 rIL_v49 260 40 7 758632 31403293 = (758632, 31403293) := by decide +kernel
private theorem hPK_v49_4 : pluckerChunk 105 31 31 12 136 21 16 cML_v49 rIL_v49 260 7 0 758632 31403293 = (758632, 31403293) := by decide +kernel
private theorem hPK_v49 : pluckerUGFast 105 31 31 12 136 21 = (758632, 31403293) := by
  apply pluckerUGFast_of_chunk hMF_v49 hsB_v49 hML_v49 hRL_v49
  rw [show 31 + 136 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_v49_0]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_v49_1]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_v49_2]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_v49_3]
  exact hPK_v49_4

theorem entry49_2601 : proved 2601 2750 sheet49 := by
  change skewCheck 2601 2750 269 2 ⟨77, 105, 31, 31, 12, 21, 254⟩ = true
  exact skewCheck_of_vals hTS_v49 hTR_v49 hPK_z49 hPK_v49 (by decide +kernel)

def sheet77 : Device := ⟨⟨70, 95, 30, 30, 13, 15, 95⟩, 279, 1⟩

private def cML_z77 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_z77 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237]
private theorem hMF_z77 : cFastB 30 30 13 125 30 30 = 252 := by decide +kernel
private theorem hsB_z77 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_z77 : buildCMid 30 30 13 125 (nmin (95 + 1) 30) 0 = cML_z77 := by decide +kernel
private theorem hRL_z77 : buildRInf 1 252 200 1 = rIL_z77 := by decide +kernel
private theorem hPK_z77_0 : pluckerChunk 95 30 30 13 125 1 15 cML_z77 rIL_z77 252 40 115 0 0 = (395767, 2281347) := by decide +kernel
private theorem hPK_z77_1 : pluckerChunk 95 30 30 13 125 1 15 cML_z77 rIL_z77 252 40 75 395767 2281347 = (922930, 16106189) := by decide +kernel
private theorem hPK_z77_2 : pluckerChunk 95 30 30 13 125 1 15 cML_z77 rIL_z77 252 40 35 922930 16106189 = (1062821, 24505504) := by decide +kernel
private theorem hPK_z77_3 : pluckerChunk 95 30 30 13 125 1 15 cML_z77 rIL_z77 252 35 0 1062821 24505504 = (1062881, 24511004) := by decide +kernel
private theorem hPK_z77 : pluckerUGFast 95 30 30 13 125 1 = (1062881, 24511004) := by
  apply pluckerUGFast_of_chunk hMF_z77 hsB_z77 hML_z77 hRL_z77
  rw [show 30 + 125 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_z77_0]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_z77_1]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_z77_2]
  exact hPK_z77_3
private def cML_v77 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_v77 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240]
private theorem hMF_v77 : cFastB 30 30 13 125 30 30 = 252 := by decide +kernel
private theorem hsB_v77 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_v77 : buildCMid 30 30 13 125 (nmin (95 + 1) 30) 0 = cML_v77 := by decide +kernel
private theorem hRL_v77 : buildRInf 15 252 200 1 = rIL_v77 := by decide +kernel
private theorem hTS_v77 : triStatsFast 95 30 30 13 = (20412, 1117221, 391125) := by decide +kernel
private theorem hTR_v77_0 : triRankChunk 70 30 30 13 80 16 0 = 372540 := by decide +kernel
private theorem hTR_v77_1 : triRankChunk 70 30 30 13 16 0 372540 = 420259 := by decide +kernel
private theorem hTR_v77 : triRankFastB 70 95 30 30 13 = 420259 := by
  apply triRankFastB_of_chunk
  rw [show 95 + 1 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_v77_0]
  exact hTR_v77_1
private theorem hPK_v77_0 : pluckerChunk 95 30 30 13 125 15 15 cML_v77 rIL_v77 252 40 115 0 0 = (318346, 6605845) := by decide +kernel
private theorem hPK_v77_1 : pluckerChunk 95 30 30 13 125 15 15 cML_v77 rIL_v77 252 40 75 318346 6605845 = (643226, 21227719) := by decide +kernel
private theorem hPK_v77_2 : pluckerChunk 95 30 30 13 125 15 15 cML_v77 rIL_v77 252 40 35 643226 21227719 = (664438, 22825750) := by decide +kernel
private theorem hPK_v77_3 : pluckerChunk 95 30 30 13 125 15 15 cML_v77 rIL_v77 252 35 0 664438 22825750 = (664438, 22825750) := by decide +kernel
private theorem hPK_v77 : pluckerUGFast 95 30 30 13 125 15 = (664438, 22825750) := by
  apply pluckerUGFast_of_chunk hMF_v77 hsB_v77 hML_v77 hRL_v77
  rw [show 30 + 125 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_v77_0]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_v77_1]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_v77_2]
  exact hPK_v77_3

theorem entry77_2901 : proved 2901 3200 sheet77 := by
  change skewCheck 2901 3200 279 1 ⟨70, 95, 30, 30, 13, 15, 95⟩ = true
  exact skewCheck_of_vals hTS_v77 hTR_v77 hPK_z77 hPK_v77 (by decide +kernel)

def sheet105 : Device := ⟨⟨60, 82, 25, 25, 10, 9, 69⟩, 319, 0⟩

private def cML_z105 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_z105 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169]
private theorem hMF_z105 : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem hsB_z105 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem hML_z105 : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_z105 := by decide +kernel
private theorem hRL_z105 : buildRInf 0 176 200 1 = rIL_z105 := by decide +kernel
private theorem hPK_z105_0 : pluckerChunk 82 25 25 10 107 0 13 cML_z105 rIL_z105 176 40 92 0 0 = (276604, 1523046) := by decide +kernel
private theorem hPK_z105_1 : pluckerChunk 82 25 25 10 107 0 13 cML_z105 rIL_z105 176 40 52 276604 1523046 = (548832, 9234140) := by decide +kernel
private theorem hPK_z105_2 : pluckerChunk 82 25 25 10 107 0 13 cML_z105 rIL_z105 176 40 12 548832 9234140 = (583055, 11249487) := by decide +kernel
private theorem hPK_z105_3 : pluckerChunk 82 25 25 10 107 0 13 cML_z105 rIL_z105 176 12 0 583055 11249487 = (583055, 11249487) := by decide +kernel
private theorem hPK_z105 : pluckerUGFast 82 25 25 10 107 0 = (583055, 11249487) := by
  apply pluckerUGFast_of_chunk hMF_z105 hsB_z105 hML_z105 hRL_z105
  rw [show 25 + 107 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_z105_0]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z105_1]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z105_2]
  exact hPK_z105_3
private def cML_v105 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_v105 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171]
private theorem hMF_v105 : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem hsB_v105 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem hML_v105 : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_v105 := by decide +kernel
private theorem hRL_v105 : buildRInf 9 176 200 1 = rIL_v105 := by decide +kernel
private theorem hTS_v105 : triStatsFast 82 25 25 10 = (12408, 583528, 196130) := by decide +kernel
private theorem hTR_v105_0 : triRankChunk 60 25 25 10 80 3 0 = 218201 := by decide +kernel
private theorem hTR_v105_1 : triRankChunk 60 25 25 10 3 0 218201 = 218786 := by decide +kernel
private theorem hTR_v105 : triRankFastB 60 82 25 25 10 = 218786 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_v105_0]
  exact hTR_v105_1
private theorem hPK_v105_0 : pluckerChunk 82 25 25 10 107 9 13 cML_v105 rIL_v105 176 40 92 0 0 = (230352, 3738637) := by decide +kernel
private theorem hPK_v105_1 : pluckerChunk 82 25 25 10 107 9 13 cML_v105 rIL_v105 176 40 52 230352 3738637 = (395462, 10630513) := by decide +kernel
private theorem hPK_v105_2 : pluckerChunk 82 25 25 10 107 9 13 cML_v105 rIL_v105 176 40 12 395462 10630513 = (397646, 10787099) := by decide +kernel
private theorem hPK_v105_3 : pluckerChunk 82 25 25 10 107 9 13 cML_v105 rIL_v105 176 12 0 397646 10787099 = (397646, 10787099) := by decide +kernel
private theorem hPK_v105 : pluckerUGFast 82 25 25 10 107 9 = (397646, 10787099) := by
  apply pluckerUGFast_of_chunk hMF_v105 hsB_v105 hML_v105 hRL_v105
  rw [show 25 + 107 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_v105_0]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v105_1]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v105_2]
  exact hPK_v105_3

theorem entry105_2751 : proved 2751 2900 sheet105 := by
  change skewCheck 2751 2900 319 0 ⟨60, 82, 25, 25, 10, 9, 69⟩ = true
  exact skewCheck_of_vals hTS_v105 hTR_v105 hPK_z105 hPK_v105 (by decide +kernel)

def sheet133 : Device := ⟨⟨53, 73, 20, 20, 7, 2, 153⟩, 8500000, 7⟩

private def cML_z133 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_z133 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98]
private theorem hMF_z133 : cFastB 20 20 7 93 20 20 = 112 := by decide +kernel
private theorem hsB_z133 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem hML_z133 : buildCMid 20 20 7 93 (nmin (73 + 1) 20) 0 = cML_z133 := by decide +kernel
private theorem hRL_z133 : buildRInf 7 112 200 1 = rIL_z133 := by decide +kernel
private theorem hPK_z133_0 : pluckerChunk 73 20 20 7 93 7 10 cML_z133 rIL_z133 112 40 73 0 0 = (145982, 2334592) := by decide +kernel
private theorem hPK_z133_1 : pluckerChunk 73 20 20 7 93 7 10 cML_z133 rIL_z133 112 40 33 145982 2334592 = (212433, 5101749) := by decide +kernel
private theorem hPK_z133_2 : pluckerChunk 73 20 20 7 93 7 10 cML_z133 rIL_z133 112 33 0 212433 5101749 = (212433, 5101749) := by decide +kernel
private theorem hPK_z133 : pluckerUGFast 73 20 20 7 93 7 = (212433, 5101749) := by
  apply pluckerUGFast_of_chunk hMF_z133 hsB_z133 hML_z133 hRL_z133
  rw [show 20 + 93 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_z133_0]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_z133_1]
  exact hPK_z133_2
private def cML_v133 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_v133 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem hMF_v133 : cFastB 20 20 7 93 20 20 = 112 := by decide +kernel
private theorem hsB_v133 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem hML_v133 : buildCMid 20 20 7 93 (nmin (73 + 1) 20) 0 = cML_v133 := by decide +kernel
private theorem hRL_v133 : buildRInf 2 112 200 1 = rIL_v133 := by decide +kernel
private theorem hTS_v133 : triStatsFast 73 20 20 7 = (7168, 296268, 88984) := by decide +kernel
private theorem hTR_v133_0 : triRankChunk 53 20 20 7 74 0 0 = 112812 := by decide +kernel
private theorem hTR_v133 : triRankFastB 53 73 20 20 7 = 112812 := by
  apply triRankFastB_of_chunk
  exact hTR_v133_0
private theorem hPK_v133_0 : pluckerChunk 73 20 20 7 93 2 10 cML_v133 rIL_v133 112 40 73 0 0 = (165054, 1655867) := by decide +kernel
private theorem hPK_v133_1 : pluckerChunk 73 20 20 7 93 2 10 cML_v133 rIL_v133 112 40 33 165054 1655867 = (261834, 5181045) := by decide +kernel
private theorem hPK_v133_2 : pluckerChunk 73 20 20 7 93 2 10 cML_v133 rIL_v133 112 33 0 261834 5181045 = (262678, 5236180) := by decide +kernel
private theorem hPK_v133 : pluckerUGFast 73 20 20 7 93 2 = (262678, 5236180) := by
  apply pluckerUGFast_of_chunk hMF_v133 hsB_v133 hML_v133 hRL_v133
  rw [show 20 + 93 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_v133_0]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_v133_1]
  exact hPK_v133_2

theorem entry133_2751 : proved 2751 2900 sheet133 := by
  change skewCheck 2751 2900 8500000 7 ⟨53, 73, 20, 20, 7, 2, 153⟩ = true
  exact skewCheck_of_vals hTS_v133 hTR_v133 hPK_z133 hPK_v133 (by decide +kernel)

def sheet161 : Device := ⟨⟨43, 59, 17, 17, 7, 1, 100⟩, 119, 1⟩

private def cML_z161 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_z161 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_z161 : cFastB 17 17 7 76 17 17 = 88 := by decide +kernel
private theorem hsB_z161 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_z161 : buildCMid 17 17 7 76 (nmin (59 + 1) 17) 0 = cML_z161 := by decide +kernel
private theorem hRL_z161 : buildRInf 1 88 200 1 = rIL_z161 := by decide +kernel
private theorem hPK_z161_0 : pluckerChunk 59 17 17 7 76 1 9 cML_z161 rIL_z161 88 40 53 0 0 = (105740, 995854) := by decide +kernel
private theorem hPK_z161_1 : pluckerChunk 59 17 17 7 76 1 9 cML_z161 rIL_z161 88 40 13 105740 995854 = (141200, 2169628) := by decide +kernel
private theorem hPK_z161_2 : pluckerChunk 59 17 17 7 76 1 9 cML_z161 rIL_z161 88 13 0 141200 2169628 = (141200, 2169628) := by decide +kernel
private theorem hPK_z161 : pluckerUGFast 59 17 17 7 76 1 = (141200, 2169628) := by
  apply pluckerUGFast_of_chunk hMF_z161 hsB_z161 hML_z161 hRL_z161
  rw [show 17 + 76 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_z161_0]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_z161_1]
  exact hPK_z161_2
private def cML_v161 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_v161 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_v161 : cFastB 17 17 7 76 17 17 = 88 := by decide +kernel
private theorem hsB_v161 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_v161 : buildCMid 17 17 7 76 (nmin (59 + 1) 17) 0 = cML_v161 := by decide +kernel
private theorem hRL_v161 : buildRInf 1 88 200 1 = rIL_v161 := by decide +kernel
private theorem hTS_v161 : triStatsFast 59 17 17 7 = (4532, 152284, 48716) := by decide +kernel
private theorem hTR_v161_0 : triRankChunk 43 17 17 7 60 0 0 = 57832 := by decide +kernel
private theorem hTR_v161 : triRankFastB 43 59 17 17 7 = 57832 := by
  apply triRankFastB_of_chunk
  exact hTR_v161_0
private theorem hPK_v161_0 : pluckerChunk 59 17 17 7 76 1 9 cML_v161 rIL_v161 88 40 53 0 0 = (105740, 995854) := by decide +kernel
private theorem hPK_v161_1 : pluckerChunk 59 17 17 7 76 1 9 cML_v161 rIL_v161 88 40 13 105740 995854 = (141200, 2169628) := by decide +kernel
private theorem hPK_v161_2 : pluckerChunk 59 17 17 7 76 1 9 cML_v161 rIL_v161 88 13 0 141200 2169628 = (141200, 2169628) := by decide +kernel
private theorem hPK_v161 : pluckerUGFast 59 17 17 7 76 1 = (141200, 2169628) := by
  apply pluckerUGFast_of_chunk hMF_v161 hsB_v161 hML_v161 hRL_v161
  rw [show 17 + 76 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_v161_0]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_v161_1]
  exact hPK_v161_2

theorem entry161_2601 : proved 2601 2750 sheet161 := by
  change skewCheck 2601 2750 119 1 ⟨43, 59, 17, 17, 7, 1, 100⟩ = true
  exact skewCheck_of_vals hTS_v161 hTR_v161 hPK_z161 hPK_v161 (by decide +kernel)

def sheet189 : Device := ⟨⟨36, 49, 14, 14, 5, 1, 110⟩, 319, 0⟩

private def cML_z189 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_z189 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem hMF_z189 : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem hsB_z189 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem hML_z189 : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_z189 := by decide +kernel
private theorem hRL_z189 : buildRInf 0 60 200 1 = rIL_z189 := by decide +kernel
private theorem hPK_z189_0 : pluckerChunk 49 14 14 5 63 0 7 cML_z189 rIL_z189 60 40 37 0 0 = (61270, 538967) := by decide +kernel
private theorem hPK_z189_1 : pluckerChunk 49 14 14 5 63 0 7 cML_z189 rIL_z189 60 37 0 61270 538967 = (71782, 865907) := by decide +kernel
private theorem hPK_z189 : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk hMF_z189 hsB_z189 hML_z189 hRL_z189
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_z189_0]
  exact hPK_z189_1
private def cML_v189 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_v189 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_v189 : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem hsB_v189 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem hML_v189 : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_v189 := by decide +kernel
private theorem hRL_v189 : buildRInf 1 60 200 1 = rIL_v189 := by decide +kernel
private theorem hTS_v189 : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem hTR_v189_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem hTR_v189 : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact hTR_v189_0
private theorem hPK_v189_0 : pluckerChunk 49 14 14 5 63 1 7 cML_v189 rIL_v189 60 40 37 0 0 = (57736, 598529) := by decide +kernel
private theorem hPK_v189_1 : pluckerChunk 49 14 14 5 63 1 7 cML_v189 rIL_v189 60 37 0 57736 598529 = (65757, 861247) := by decide +kernel
private theorem hPK_v189 : pluckerUGFast 49 14 14 5 63 1 = (65757, 861247) := by
  apply pluckerUGFast_of_chunk hMF_v189 hsB_v189 hML_v189 hRL_v189
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_v189_0]
  exact hPK_v189_1

theorem entry189_2601 : proved 2601 2750 sheet189 := by
  change skewCheck 2601 2750 319 0 ⟨36, 49, 14, 14, 5, 1, 110⟩ = true
  exact skewCheck_of_vals hTS_v189 hTR_v189 hPK_z189 hPK_v189 (by decide +kernel)

def sheet217 : Device := ⟨⟨31, 43, 12, 12, 4, 0, 137⟩, 229, 0⟩

private def cML_z217 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_z217 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_z217 : cFastB 12 12 4 55 12 12 = 45 := by decide +kernel
private theorem hsB_z217 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_z217 : buildCMid 12 12 4 55 (nmin (43 + 1) 12) 0 = cML_z217 := by decide +kernel
private theorem hRL_z217 : buildRInf 0 45 200 1 = rIL_z217 := by decide +kernel
private theorem hPK_z217_0 : pluckerChunk 43 12 12 4 55 0 6 cML_z217 rIL_z217 45 40 27 0 0 = (38656, 356100) := by decide +kernel
private theorem hPK_z217_1 : pluckerChunk 43 12 12 4 55 0 6 cML_z217 rIL_z217 45 27 0 38656 356100 = (41592, 447415) := by decide +kernel
private theorem hPK_z217 : pluckerUGFast 43 12 12 4 55 0 = (41592, 447415) := by
  apply pluckerUGFast_of_chunk hMF_z217 hsB_z217 hML_z217 hRL_z217
  rw [show 12 + 55 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_z217_0]
  exact hPK_z217_1
private def cML_v217 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_v217 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_v217 : cFastB 12 12 4 55 12 12 = 45 := by decide +kernel
private theorem hsB_v217 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_v217 : buildCMid 12 12 4 55 (nmin (43 + 1) 12) 0 = cML_v217 := by decide +kernel
private theorem hRL_v217 : buildRInf 0 45 200 1 = rIL_v217 := by decide +kernel
private theorem hTS_v217 : triStatsFast 43 12 12 4 = (1710, 41700, 12530) := by decide +kernel
private theorem hTR_v217_0 : triRankChunk 31 12 12 4 44 0 0 = 15730 := by decide +kernel
private theorem hTR_v217 : triRankFastB 31 43 12 12 4 = 15730 := by
  apply triRankFastB_of_chunk
  exact hTR_v217_0
private theorem hPK_v217_0 : pluckerChunk 43 12 12 4 55 0 6 cML_v217 rIL_v217 45 40 27 0 0 = (38656, 356100) := by decide +kernel
private theorem hPK_v217_1 : pluckerChunk 43 12 12 4 55 0 6 cML_v217 rIL_v217 45 27 0 38656 356100 = (41592, 447415) := by decide +kernel
private theorem hPK_v217 : pluckerUGFast 43 12 12 4 55 0 = (41592, 447415) := by
  apply pluckerUGFast_of_chunk hMF_v217 hsB_v217 hML_v217 hRL_v217
  rw [show 12 + 55 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_v217_0]
  exact hPK_v217_1

theorem entry217_2751 : proved 2751 2900 sheet217 := by
  change skewCheck 2751 2900 229 0 ⟨31, 43, 12, 12, 4, 0, 137⟩ = true
  exact skewCheck_of_vals hTS_v217 hTR_v217 hPK_z217 hPK_v217 (by decide +kernel)


end Koala7039.Projection.Cases
