import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet11 : Device := ⟨⟨113, 154, 49, 49, 21, 49, 199⟩, 265, 0⟩

private def cML_z11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 428, 448, 467, 485, 502, 518, 533, 547, 560, 572, 583, 593, 602, 610, 617, 623, 628, 632, 635, 637]
private def rIL_z11 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600, 625]
private theorem hMF_z11 : cFastB 49 49 21 203 49 49 = 638 := by decide +kernel
private theorem hsB_z11 : Nat.sqrt 638 = 25 := by decide +kernel
private theorem hML_z11 : buildCMid 49 49 21 203 (nmin (154 + 1) 49) 0 = cML_z11 := by decide +kernel
private theorem hRL_z11 : buildRInf 0 638 200 1 = rIL_z11 := by decide +kernel
private theorem hPK_z11_0 : pluckerChunk 154 49 49 21 203 0 25 cML_z11 rIL_z11 638 40 212 0 0 = (811951, 3265190) := by decide +kernel
private theorem hPK_z11_1 : pluckerChunk 154 49 49 21 203 0 25 cML_z11 rIL_z11 638 40 172 811951 3265190 = (3719390, 38904789) := by decide +kernel
private theorem hPK_z11_2 : pluckerChunk 154 49 49 21 203 0 25 cML_z11 rIL_z11 638 40 132 3719390 38904789 = (5929035, 132253905) := by decide +kernel
private theorem hPK_z11_3 : pluckerChunk 154 49 49 21 203 0 25 cML_z11 rIL_z11 638 40 92 5929035 132253905 = (7120601, 228315229) := by decide +kernel
private theorem hPK_z11_4 : pluckerChunk 154 49 49 21 203 0 25 cML_z11 rIL_z11 638 40 52 7120601 228315229 = (7392751, 259510813) := by decide +kernel
private theorem hPK_z11_5 : pluckerChunk 154 49 49 21 203 0 25 cML_z11 rIL_z11 638 40 12 7392751 259510813 = (7392928, 259537204) := by decide +kernel
private theorem hPK_z11_6 : pluckerChunk 154 49 49 21 203 0 25 cML_z11 rIL_z11 638 12 0 7392928 259537204 = (7392928, 259537204) := by decide +kernel
private theorem hPK_z11 : pluckerUGFast 154 49 49 21 203 0 = (7392928, 259537204) := by
  apply pluckerUGFast_of_chunk hMF_z11 hsB_z11 hML_z11 hRL_z11
  rw [show 49 + 203 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_0]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_1]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_2]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_3]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_4]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_5]
  exact hPK_z11_6
private def cML_v11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 428, 448, 467, 485, 502, 518, 533, 547, 560, 572, 583, 593, 602, 610, 617, 623, 628, 632, 635, 637]
private def rIL_v11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631]
private theorem hMF_v11 : cFastB 49 49 21 203 49 49 = 638 := by decide +kernel
private theorem hsB_v11 : Nat.sqrt 638 = 25 := by decide +kernel
private theorem hML_v11 : buildCMid 49 49 21 203 (nmin (154 + 1) 49) 0 = cML_v11 := by decide +kernel
private theorem hRL_v11 : buildRInf 49 638 200 1 = rIL_v11 := by decide +kernel
private theorem hTS_v11 : triStatsFast 154 49 49 21 = (83259, 7395696, 2612610) := by decide +kernel
private theorem hTR_v11_0 : triRankChunk 113 49 49 21 80 75 0 = 644885 := by decide +kernel
private theorem hTR_v11_1 : triRankChunk 113 49 49 21 75 0 644885 = 2734341 := by decide +kernel
private theorem hTR_v11 : triRankFastB 113 154 49 49 21 = 2734341 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_v11_0]
  exact hTR_v11_1
private theorem hPK_v11_0 : pluckerChunk 154 49 49 21 203 49 25 cML_v11 rIL_v11 638 40 212 0 0 = (520401, 27606528) := by decide +kernel
private theorem hPK_v11_1 : pluckerChunk 154 49 49 21 203 49 25 cML_v11 rIL_v11 638 40 172 520401 27606528 = (2077508, 130716881) := by decide +kernel
private theorem hPK_v11_2 : pluckerChunk 154 49 49 21 203 49 25 cML_v11 rIL_v11 638 40 132 2077508 130716881 = (2704312, 194623038) := by decide +kernel
private theorem hPK_v11_3 : pluckerChunk 154 49 49 21 203 49 25 cML_v11 rIL_v11 638 40 92 2704312 194623038 = (2722463, 197073516) := by decide +kernel
private theorem hPK_v11_4 : pluckerChunk 154 49 49 21 203 49 25 cML_v11 rIL_v11 638 40 52 2722463 197073516 = (2722463, 197073516) := by decide +kernel
private theorem hPK_v11_5 : pluckerChunk 154 49 49 21 203 49 25 cML_v11 rIL_v11 638 40 12 2722463 197073516 = (2722463, 197073516) := by decide +kernel
private theorem hPK_v11_6 : pluckerChunk 154 49 49 21 203 49 25 cML_v11 rIL_v11 638 12 0 2722463 197073516 = (2722463, 197073516) := by decide +kernel
private theorem hPK_v11 : pluckerUGFast 154 49 49 21 203 49 = (2722463, 197073516) := by
  apply pluckerUGFast_of_chunk hMF_v11 hsB_v11 hML_v11 hRL_v11
  rw [show 49 + 203 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_0]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_1]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_2]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_3]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_4]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_5]
  exact hPK_v11_6

theorem entry11_2601 : proved 2601 2750 sheet11 := by
  change skewCheck 2601 2750 265 0 ⟨113, 154, 49, 49, 21, 49, 199⟩ = true
  exact skewCheck_of_vals hTS_v11 hTR_v11 hPK_z11 hPK_v11 (by decide +kernel)

def sheet39 : Device := ⟨⟨80, 110, 31, 31, 11, 10, 164⟩, 8500000, 11⟩

private def cML_z39 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_z39 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem hMF_z39 : cFastB 31 31 11 141 31 31 = 252 := by decide +kernel
private theorem hsB_z39 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_z39 : buildCMid 31 31 11 141 (nmin (110 + 1) 31) 0 = cML_z39 := by decide +kernel
private theorem hRL_z39 : buildRInf 11 252 200 1 = rIL_z39 := by decide +kernel
private theorem hPK_z39_0 : pluckerChunk 110 31 31 11 141 11 15 cML_z39 rIL_z39 252 40 132 0 0 = (412127, 6843148) := by decide +kernel
private theorem hPK_z39_1 : pluckerChunk 110 31 31 11 141 11 15 cML_z39 rIL_z39 252 40 92 412127 6843148 = (930967, 28479708) := by decide +kernel
private theorem hPK_z39_2 : pluckerChunk 110 31 31 11 141 11 15 cML_z39 rIL_z39 252 40 52 930967 28479708 = (1058420, 38136842) := by decide +kernel
private theorem hPK_z39_3 : pluckerChunk 110 31 31 11 141 11 15 cML_z39 rIL_z39 252 40 12 1058420 38136842 = (1058420, 38136842) := by decide +kernel
private theorem hPK_z39_4 : pluckerChunk 110 31 31 11 141 11 15 cML_z39 rIL_z39 252 12 0 1058420 38136842 = (1058420, 38136842) := by decide +kernel
private theorem hPK_z39 : pluckerUGFast 110 31 31 11 141 11 = (1058420, 38136842) := by
  apply pluckerUGFast_of_chunk hMF_z39 hsB_z39 hML_z39 hRL_z39
  rw [show 31 + 141 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_z39_0]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_z39_1]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z39_2]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z39_3]
  exact hPK_z39_4
private def cML_v39 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_v39 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235]
private theorem hMF_v39 : cFastB 31 31 11 141 31 31 = 252 := by decide +kernel
private theorem hsB_v39 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_v39 : buildCMid 31 31 11 141 (nmin (110 + 1) 31) 0 = cML_v39 := by decide +kernel
private theorem hRL_v39 : buildRInf 10 252 200 1 = rIL_v39 := by decide +kernel
private theorem hTS_v39 : triStatsFast 110 31 31 11 = (24066, 1504020, 465830) := by decide +kernel
private theorem hTR_v39_0 : triRankChunk 80 31 31 11 80 31 0 = 337476 := by decide +kernel
private theorem hTR_v39_1 : triRankChunk 80 31 31 11 31 0 337476 = 567216 := by decide +kernel
private theorem hTR_v39 : triRankFastB 80 110 31 31 11 = 567216 := by
  apply triRankFastB_of_chunk
  rw [show 110 + 1 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_v39_0]
  exact hTR_v39_1
private theorem hPK_v39_0 : pluckerChunk 110 31 31 11 141 10 15 cML_v39 rIL_v39 252 40 132 0 0 = (417405, 6498456) := by decide +kernel
private theorem hPK_v39_1 : pluckerChunk 110 31 31 11 141 10 15 cML_v39 rIL_v39 252 40 92 417405 6498456 = (947765, 28030216) := by decide +kernel
private theorem hPK_v39_2 : pluckerChunk 110 31 31 11 141 10 15 cML_v39 rIL_v39 252 40 52 947765 28030216 = (1084595, 38286549) := by decide +kernel
private theorem hPK_v39_3 : pluckerChunk 110 31 31 11 141 10 15 cML_v39 rIL_v39 252 40 12 1084595 38286549 = (1084595, 38286549) := by decide +kernel
private theorem hPK_v39_4 : pluckerChunk 110 31 31 11 141 10 15 cML_v39 rIL_v39 252 12 0 1084595 38286549 = (1084595, 38286549) := by decide +kernel
private theorem hPK_v39 : pluckerUGFast 110 31 31 11 141 10 = (1084595, 38286549) := by
  apply pluckerUGFast_of_chunk hMF_v39 hsB_v39 hML_v39 hRL_v39
  rw [show 31 + 141 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_v39_0]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_v39_1]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v39_2]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v39_3]
  exact hPK_v39_4

theorem entry39_2901 : proved 2901 3200 sheet39 := by
  change skewCheck 2901 3200 8500000 11 ⟨80, 110, 31, 31, 11, 10, 164⟩ = true
  exact skewCheck_of_vals hTS_v39 hTR_v39 hPK_z39 hPK_v39 (by decide +kernel)

def sheet67 : Device := ⟨⟨73, 100, 30, 30, 11, 3, 136⟩, 8500000, 11⟩

private def cML_z67 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 185, 195, 204, 212, 219, 225, 230, 234, 237, 239]
private def rIL_z67 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222]
private theorem hMF_z67 : cFastB 30 30 11 130 30 30 = 240 := by decide +kernel
private theorem hsB_z67 : Nat.sqrt 240 = 15 := by decide +kernel
private theorem hML_z67 : buildCMid 30 30 11 130 (nmin (100 + 1) 30) 0 = cML_z67 := by decide +kernel
private theorem hRL_z67 : buildRInf 11 240 200 1 = rIL_z67 := by decide +kernel
private theorem hPK_z67_0 : pluckerChunk 100 30 30 11 130 11 15 cML_z67 rIL_z67 240 40 120 0 0 = (353628, 5953273) := by decide +kernel
private theorem hPK_z67_1 : pluckerChunk 100 30 30 11 130 11 15 cML_z67 rIL_z67 240 40 80 353628 5953273 = (748508, 22511073) := by decide +kernel
private theorem hPK_z67_2 : pluckerChunk 100 30 30 11 130 11 15 cML_z67 rIL_z67 240 40 40 748508 22511073 = (804463, 26628508) := by decide +kernel
private theorem hPK_z67_3 : pluckerChunk 100 30 30 11 130 11 15 cML_z67 rIL_z67 240 40 0 804463 26628508 = (804463, 26628508) := by decide +kernel
private theorem hPK_z67 : pluckerUGFast 100 30 30 11 130 11 = (804463, 26628508) := by
  apply pluckerUGFast_of_chunk hMF_z67 hsB_z67 hML_z67 hRL_z67
  rw [show 30 + 130 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_z67_0]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_z67_1]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_z67_2]
  exact hPK_z67_3
private def cML_v67 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 185, 195, 204, 212, 219, 225, 230, 234, 237, 239]
private def rIL_v67 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238]
private theorem hMF_v67 : cFastB 30 30 11 130 30 30 = 240 := by decide +kernel
private theorem hsB_v67 : Nat.sqrt 240 = 15 := by decide +kernel
private theorem hML_v67 : buildCMid 30 30 11 130 (nmin (100 + 1) 30) 0 = cML_v67 := by decide +kernel
private theorem hRL_v67 : buildRInf 3 240 200 1 = rIL_v67 := by decide +kernel
private theorem hTS_v67 : triStatsFast 100 30 30 11 = (20640, 1181380, 387684) := by decide +kernel
private theorem hTR_v67_0 : triRankChunk 73 30 30 11 80 21 0 = 348150 := by decide +kernel
private theorem hTR_v67_1 : triRankChunk 73 30 30 11 21 0 348150 = 441740 := by decide +kernel
private theorem hTR_v67 : triRankFastB 73 100 30 30 11 = 441740 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_v67_0]
  exact hTR_v67_1
private theorem hPK_v67_0 : pluckerChunk 100 30 30 11 130 3 15 cML_v67 rIL_v67 240 40 120 0 0 = (396783, 3265851) := by decide +kernel
private theorem hPK_v67_1 : pluckerChunk 100 30 30 11 130 3 15 cML_v67 rIL_v67 240 40 80 396783 3265851 = (901130, 18906142) := by decide +kernel
private theorem hPK_v67_2 : pluckerChunk 100 30 30 11 130 3 15 cML_v67 rIL_v67 240 40 40 901130 18906142 = (1033595, 27540103) := by decide +kernel
private theorem hPK_v67_3 : pluckerChunk 100 30 30 11 130 3 15 cML_v67 rIL_v67 240 40 0 1033595 27540103 = (1033617, 27542255) := by decide +kernel
private theorem hPK_v67 : pluckerUGFast 100 30 30 11 130 3 = (1033617, 27542255) := by
  apply pluckerUGFast_of_chunk hMF_v67 hsB_v67 hML_v67 hRL_v67
  rw [show 30 + 130 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_v67_0]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_v67_1]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_v67_2]
  exact hPK_v67_3

theorem entry67_2031 : proved 2031 2340 sheet67 := by
  change skewCheck 2031 2340 8500000 11 ⟨73, 100, 30, 30, 11, 3, 136⟩ = true
  exact skewCheck_of_vals hTS_v67 hTR_v67 hPK_z67 hPK_v67 (by decide +kernel)

def sheet95 : Device := ⟨⟨62, 85, 24, 24, 9, 16, 200⟩, 229, 0⟩

private def cML_z95 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_z95 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156]
private theorem hMF_z95 : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem hsB_z95 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem hML_z95 : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_z95 := by decide +kernel
private theorem hRL_z95 : buildRInf 0 160 200 1 = rIL_z95 := by decide +kernel
private theorem hPK_z95_0 : pluckerChunk 85 24 24 9 109 0 12 cML_z95 rIL_z95 160 40 93 0 0 = (271686, 1579470) := by decide +kernel
private theorem hPK_z95_1 : pluckerChunk 85 24 24 9 109 0 12 cML_z95 rIL_z95 160 40 53 271686 1579470 = (533242, 9377822) := by decide +kernel
private theorem hPK_z95_2 : pluckerChunk 85 24 24 9 109 0 12 cML_z95 rIL_z95 160 40 13 533242 9377822 = (570966, 11673088) := by decide +kernel
private theorem hPK_z95_3 : pluckerChunk 85 24 24 9 109 0 12 cML_z95 rIL_z95 160 13 0 570966 11673088 = (570966, 11673088) := by decide +kernel
private theorem hPK_z95 : pluckerUGFast 85 24 24 9 109 0 = (570966, 11673088) := by
  apply pluckerUGFast_of_chunk hMF_z95 hsB_z95 hML_z95 hRL_z95
  rw [show 24 + 109 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_z95_0]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_z95_1]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_z95_2]
  exact hPK_z95_3
private def cML_v95 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_v95 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem hMF_v95 : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem hsB_v95 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem hML_v95 : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_v95 := by decide +kernel
private theorem hRL_v95 : buildRInf 16 160 200 1 = rIL_v95 := by decide +kernel
private theorem hTS_v95 : triStatsFast 85 24 24 9 = (11840, 571880, 178430) := by decide +kernel
private theorem hTR_v95_0 : triRankChunk 62 24 24 9 80 6 0 = 214353 := by decide +kernel
private theorem hTR_v95_1 : triRankChunk 62 24 24 9 6 0 214353 = 217615 := by decide +kernel
private theorem hTR_v95 : triRankFastB 62 85 24 24 9 = 217615 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_v95_0]
  exact hTR_v95_1
private theorem hPK_v95_0 : pluckerChunk 85 24 24 9 109 16 12 cML_v95 rIL_v95 160 40 93 0 0 = (199845, 4732680) := by decide +kernel
private theorem hPK_v95_1 : pluckerChunk 85 24 24 9 109 16 12 cML_v95 rIL_v95 160 40 53 199845 4732680 = (320640, 10624439) := by decide +kernel
private theorem hPK_v95_2 : pluckerChunk 85 24 24 9 109 16 12 cML_v95 rIL_v95 160 40 13 320640 10624439 = (320797, 10637052) := by decide +kernel
private theorem hPK_v95_3 : pluckerChunk 85 24 24 9 109 16 12 cML_v95 rIL_v95 160 13 0 320797 10637052 = (320797, 10637052) := by decide +kernel
private theorem hPK_v95 : pluckerUGFast 85 24 24 9 109 16 = (320797, 10637052) := by
  apply pluckerUGFast_of_chunk hMF_v95 hsB_v95 hML_v95 hRL_v95
  rw [show 24 + 109 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_v95_0]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_v95_1]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_v95_2]
  exact hPK_v95_3

theorem entry95_2751 : proved 2751 2900 sheet95 := by
  change skewCheck 2751 2900 229 0 ⟨62, 85, 24, 24, 9, 16, 200⟩ = true
  exact skewCheck_of_vals hTS_v95 hTR_v95 hPK_z95 hPK_v95 (by decide +kernel)

def sheet123 : Device := ⟨⟨55, 75, 23, 23, 9, 4, 94⟩, 229, 0⟩

private def cML_z123 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_z123 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144]
private theorem hMF_z123 : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem hsB_z123 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem hML_z123 : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_z123 := by decide +kernel
private theorem hRL_z123 : buildRInf 0 150 200 1 = rIL_z123 := by decide +kernel
private theorem hPK_z123_0 : pluckerChunk 75 23 23 9 98 0 12 cML_z123 rIL_z123 150 40 81 0 0 = (223402, 1338514) := by decide +kernel
private theorem hPK_z123_1 : pluckerChunk 75 23 23 9 98 0 12 cML_z123 rIL_z123 150 40 41 223402 1338514 = (405500, 6741116) := by decide +kernel
private theorem hPK_z123_2 : pluckerChunk 75 23 23 9 98 0 12 cML_z123 rIL_z123 150 40 1 405500 6741116 = (415994, 7357614) := by decide +kernel
private theorem hPK_z123_3 : pluckerChunk 75 23 23 9 98 0 12 cML_z123 rIL_z123 150 1 0 415994 7357614 = (415994, 7357614) := by decide +kernel
private theorem hPK_z123 : pluckerUGFast 75 23 23 9 98 0 = (415994, 7357614) := by
  apply pluckerUGFast_of_chunk hMF_z123 hsB_z123 hML_z123 hRL_z123
  rw [show 23 + 98 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z123_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z123_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z123_2]
  exact hPK_z123_3
private def cML_v123 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_v123 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139]
private theorem hMF_v123 : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem hsB_v123 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem hML_v123 : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_v123 := by decide +kernel
private theorem hRL_v123 : buildRInf 4 150 200 1 = rIL_v123 := by decide +kernel
private theorem hTS_v123 : triStatsFast 75 23 23 9 = (9675, 416425, 140120) := by decide +kernel
private theorem hTR_v123_0 : triRankChunk 55 23 23 9 76 0 0 = 156921 := by decide +kernel
private theorem hTR_v123 : triRankFastB 55 75 23 23 9 = 156921 := by
  apply triRankFastB_of_chunk
  exact hTR_v123_0
private theorem hPK_v123_0 : pluckerChunk 75 23 23 9 98 4 12 cML_v123 rIL_v123 150 40 81 0 0 = (202195, 2291508) := by decide +kernel
private theorem hPK_v123_1 : pluckerChunk 75 23 23 9 98 4 12 cML_v123 rIL_v123 150 40 41 202195 2291508 = (334510, 7143646) := by decide +kernel
private theorem hPK_v123_2 : pluckerChunk 75 23 23 9 98 4 12 cML_v123 rIL_v123 150 40 1 334510 7143646 = (335918, 7236588) := by decide +kernel
private theorem hPK_v123_3 : pluckerChunk 75 23 23 9 98 4 12 cML_v123 rIL_v123 150 1 0 335918 7236588 = (335918, 7236588) := by decide +kernel
private theorem hPK_v123 : pluckerUGFast 75 23 23 9 98 4 = (335918, 7236588) := by
  apply pluckerUGFast_of_chunk hMF_v123 hsB_v123 hML_v123 hRL_v123
  rw [show 23 + 98 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v123_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v123_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v123_2]
  exact hPK_v123_3

theorem entry123_2031 : proved 2031 2340 sheet123 := by
  change skewCheck 2031 2340 229 0 ⟨55, 75, 23, 23, 9, 4, 94⟩ = true
  exact skewCheck_of_vals hTS_v123 hTR_v123 hPK_z123 hPK_v123 (by decide +kernel)

def sheet151 : Device := ⟨⟨46, 63, 18, 18, 7, 5, 65⟩, 229, 0⟩

private def cML_z151 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_z151 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem hMF_z151 : cFastB 18 18 7 81 18 18 = 96 := by decide +kernel
private theorem hsB_z151 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem hML_z151 : buildCMid 18 18 7 81 (nmin (63 + 1) 18) 0 = cML_z151 := by decide +kernel
private theorem hRL_z151 : buildRInf 0 96 200 1 = rIL_z151 := by decide +kernel
private theorem hPK_z151_0 : pluckerChunk 63 18 18 7 81 0 9 cML_z151 rIL_z151 96 40 59 0 0 = (128971, 971509) := by decide +kernel
private theorem hPK_z151_1 : pluckerChunk 63 18 18 7 81 0 9 cML_z151 rIL_z151 96 40 19 128971 971509 = (189091, 2887924) := by decide +kernel
private theorem hPK_z151_2 : pluckerChunk 63 18 18 7 81 0 9 cML_z151 rIL_z151 96 19 0 189091 2887924 = (189097, 2888295) := by decide +kernel
private theorem hPK_z151 : pluckerUGFast 63 18 18 7 81 0 = (189097, 2888295) := by
  apply pluckerUGFast_of_chunk hMF_z151 hsB_z151 hML_z151 hRL_z151
  rw [show 18 + 81 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_z151_0]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_z151_1]
  exact hPK_z151_2
private def cML_v151 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_v151 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87]
private theorem hMF_v151 : cFastB 18 18 7 81 18 18 = 96 := by decide +kernel
private theorem hsB_v151 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem hML_v151 : buildCMid 18 18 7 81 (nmin (63 + 1) 18) 0 = cML_v151 := by decide +kernel
private theorem hRL_v151 : buildRInf 5 96 200 1 = rIL_v151 := by decide +kernel
private theorem hTS_v151 : triStatsFast 63 18 18 7 = (5280, 189256, 59732) := by decide +kernel
private theorem hTR_v151_0 : triRankChunk 46 18 18 7 64 0 0 = 72280 := by decide +kernel
private theorem hTR_v151 : triRankFastB 46 63 18 18 7 = 72280 := by
  apply triRankFastB_of_chunk
  exact hTR_v151_0
private theorem hPK_v151_0 : pluckerChunk 63 18 18 7 81 5 9 cML_v151 rIL_v151 96 40 59 0 0 = (108939, 1556306) := by decide +kernel
private theorem hPK_v151_1 : pluckerChunk 63 18 18 7 81 5 9 cML_v151 rIL_v151 96 40 19 108939 1556306 = (141815, 2811748) := by decide +kernel
private theorem hPK_v151_2 : pluckerChunk 63 18 18 7 81 5 9 cML_v151 rIL_v151 96 19 0 141815 2811748 = (141815, 2811748) := by decide +kernel
private theorem hPK_v151 : pluckerUGFast 63 18 18 7 81 5 = (141815, 2811748) := by
  apply pluckerUGFast_of_chunk hMF_v151 hsB_v151 hML_v151 hRL_v151
  rw [show 18 + 81 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_v151_0]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_v151_1]
  exact hPK_v151_2

theorem entry151_3201 : proved 3201 3429 sheet151 := by
  change skewCheck 3201 3429 229 0 ⟨46, 63, 18, 18, 7, 5, 65⟩ = true
  exact skewCheck_of_vals hTS_v151 hTR_v151 hPK_z151 hPK_v151 (by decide +kernel)

def sheet179 : Device := ⟨⟨39, 53, 16, 16, 6, 2, 71⟩, 319, 0⟩

private def cML_z179 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_z179 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem hMF_z179 : cFastB 16 16 6 69 16 16 = 77 := by decide +kernel
private theorem hsB_z179 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem hML_z179 : buildCMid 16 16 6 69 (nmin (53 + 1) 16) 0 = cML_z179 := by decide +kernel
private theorem hRL_z179 : buildRInf 0 77 200 1 = rIL_z179 := by decide +kernel
private theorem hPK_z179_0 : pluckerChunk 53 16 16 6 69 0 8 cML_z179 rIL_z179 77 40 45 0 0 = (85025, 690402) := by decide +kernel
private theorem hPK_z179_1 : pluckerChunk 53 16 16 6 69 0 8 cML_z179 rIL_z179 77 40 5 85025 690402 = (107360, 1371795) := by decide +kernel
private theorem hPK_z179_2 : pluckerChunk 53 16 16 6 69 0 8 cML_z179 rIL_z179 77 5 0 107360 1371795 = (107360, 1371795) := by decide +kernel
private theorem hPK_z179 : pluckerUGFast 53 16 16 6 69 0 = (107360, 1371795) := by
  apply pluckerUGFast_of_chunk hMF_z179 hsB_z179 hML_z179 hRL_z179
  rw [show 16 + 69 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_z179_0]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_z179_1]
  exact hPK_z179_2
private def cML_v179 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_v179 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72]
private theorem hMF_v179 : cFastB 16 16 6 69 16 16 = 77 := by decide +kernel
private theorem hsB_v179 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem hML_v179 : buildCMid 16 16 6 69 (nmin (53 + 1) 16) 0 = cML_v179 := by decide +kernel
private theorem hRL_v179 : buildRInf 2 77 200 1 = rIL_v179 := by decide +kernel
private theorem hTS_v179 : triStatsFast 53 16 16 6 = (3542, 107492, 35308) := by decide +kernel
private theorem hTR_v179_0 : triRankChunk 39 16 16 6 54 0 0 = 41306 := by decide +kernel
private theorem hTR_v179 : triRankFastB 39 53 16 16 6 = 41306 := by
  apply triRankFastB_of_chunk
  exact hTR_v179_0
private theorem hPK_v179_0 : pluckerChunk 53 16 16 6 69 2 8 cML_v179 rIL_v179 77 40 45 0 0 = (77108, 856754) := by decide +kernel
private theorem hPK_v179_1 : pluckerChunk 53 16 16 6 69 2 8 cML_v179 rIL_v179 77 40 5 77108 856754 = (91994, 1356685) := by decide +kernel
private theorem hPK_v179_2 : pluckerChunk 53 16 16 6 69 2 8 cML_v179 rIL_v179 77 5 0 91994 1356685 = (91994, 1356685) := by decide +kernel
private theorem hPK_v179 : pluckerUGFast 53 16 16 6 69 2 = (91994, 1356685) := by
  apply pluckerUGFast_of_chunk hMF_v179 hsB_v179 hML_v179 hRL_v179
  rw [show 16 + 69 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_v179_0]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_v179_1]
  exact hPK_v179_2

theorem entry179_2751 : proved 2751 2900 sheet179 := by
  change skewCheck 2751 2900 319 0 ⟨39, 53, 16, 16, 6, 2, 71⟩ = true
  exact skewCheck_of_vals hTS_v179 hTR_v179 hPK_z179 hPK_v179 (by decide +kernel)

def sheet207 : Device := ⟨⟨33, 45, 13, 13, 5, 0, 59⟩, 319, 0⟩

private def cML_z207 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_z207 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_z207 : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem hsB_z207 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_z207 : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_z207 := by decide +kernel
private theorem hRL_z207 : buildRInf 0 54 200 1 = rIL_z207 := by decide +kernel
private theorem hPK_z207_0 : pluckerChunk 45 13 13 5 58 0 7 cML_z207 rIL_z207 54 40 31 0 0 = (49146, 437433) := by decide +kernel
private theorem hPK_z207_1 : pluckerChunk 45 13 13 5 58 0 7 cML_z207 rIL_z207 54 31 0 49146 437433 = (54628, 605457) := by decide +kernel
private theorem hPK_z207 : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk hMF_z207 hsB_z207 hML_z207 hRL_z207
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_z207_0]
  exact hPK_z207_1
private def cML_v207 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_v207 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_v207 : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem hsB_v207 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_v207 : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_v207 := by decide +kernel
private theorem hRL_v207 : buildRInf 0 54 200 1 = rIL_v207 := by decide +kernel
private theorem hTS_v207 : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel
private theorem hTR_v207_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
private theorem hTR_v207 : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact hTR_v207_0
private theorem hPK_v207_0 : pluckerChunk 45 13 13 5 58 0 7 cML_v207 rIL_v207 54 40 31 0 0 = (49146, 437433) := by decide +kernel
private theorem hPK_v207_1 : pluckerChunk 45 13 13 5 58 0 7 cML_v207 rIL_v207 54 31 0 49146 437433 = (54628, 605457) := by decide +kernel
private theorem hPK_v207 : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk hMF_v207 hsB_v207 hML_v207 hRL_v207
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_v207_0]
  exact hPK_v207_1

theorem entry207_2751 : proved 2751 2900 sheet207 := by
  change skewCheck 2751 2900 319 0 ⟨33, 45, 13, 13, 5, 0, 59⟩ = true
  exact skewCheck_of_vals hTS_v207 hTR_v207 hPK_z207 hPK_v207 (by decide +kernel)


end Koala7039.Projection.Cases
