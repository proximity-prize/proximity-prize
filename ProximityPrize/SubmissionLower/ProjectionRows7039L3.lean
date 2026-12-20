import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
namespace Koala7039.Projection
open Koala7000.MiddleBanks
def device33 : Device := ⟨⟨115, 157, 48, 48, 19, 16, 152⟩, 8500000, 19⟩

private def cML_z33 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_z33 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586]
private theorem hMF_z33 : cFastB 48 48 19 205 48 48 = 600 := by decide +kernel
private theorem hsB_z33 : Nat.sqrt 600 = 24 := by decide +kernel
private theorem hML_z33 : buildCMid 48 48 19 205 (nmin (157 + 1) 48) 0 = cML_z33 := by decide +kernel
private theorem hRL_z33 : buildRInf 19 600 200 1 = rIL_z33 := by decide +kernel
private theorem hPK_z33_0 : pluckerChunk 157 48 48 19 205 19 24 cML_z33 rIL_z33 600 40 213 0 0 = (716751, 16505235) := by decide +kernel
private theorem hPK_z33_1 : pluckerChunk 157 48 48 19 205 19 24 cML_z33 rIL_z33 600 40 173 716751 16505235 = (2957906, 99956005) := by decide +kernel
private theorem hPK_z33_2 : pluckerChunk 157 48 48 19 205 19 24 cML_z33 rIL_z33 600 40 133 2957906 99956005 = (4327706, 202849005) := by decide +kernel
private theorem hPK_z33_3 : pluckerChunk 157 48 48 19 205 19 24 cML_z33 rIL_z33 600 40 93 4327706 202849005 = (4752146, 250139840) := by decide +kernel
private theorem hPK_z33_4 : pluckerChunk 157 48 48 19 205 19 24 cML_z33 rIL_z33 600 40 53 4752146 250139840 = (4754396, 250469009) := by decide +kernel
private theorem hPK_z33_5 : pluckerChunk 157 48 48 19 205 19 24 cML_z33 rIL_z33 600 40 13 4754396 250469009 = (4754396, 250469009) := by decide +kernel
private theorem hPK_z33_6 : pluckerChunk 157 48 48 19 205 19 24 cML_z33 rIL_z33 600 13 0 4754396 250469009 = (4754396, 250469009) := by decide +kernel
private theorem hPK_z33 : pluckerUGFast 157 48 48 19 205 19 = (4754396, 250469009) := by
  apply pluckerUGFast_of_chunk hMF_z33 hsB_z33 hML_z33 hRL_z33
  rw [show 48 + 205 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_z33_0]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_z33_1]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_z33_2]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_z33_3]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_z33_4]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_z33_5]
  exact hPK_z33_6
private def cML_v33 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_v33 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584]
private theorem hMF_v33 : cFastB 48 48 19 205 48 48 = 600 := by decide +kernel
private theorem hsB_v33 : Nat.sqrt 600 = 24 := by decide +kernel
private theorem hML_v33 : buildCMid 48 48 19 205 (nmin (157 + 1) 48) 0 = cML_v33 := by decide +kernel
private theorem hRL_v33 : buildRInf 16 600 200 1 = rIL_v33 := by decide +kernel
private theorem hTS_v33 : triStatsFast 157 48 48 19 = (80400, 7243750, 2450280) := by decide +kernel
private theorem hTR_v33_0 : triRankChunk 115 48 48 19 80 78 0 = 577836 := by decide +kernel
private theorem hTR_v33_1 : triRankChunk 115 48 48 19 78 0 577836 = 2700411 := by decide +kernel
private theorem hTR_v33 : triRankFastB 115 157 48 48 19 = 2700411 := by
  apply triRankFastB_of_chunk
  rw [show 157 + 1 = 80 + 78 by decide, triRankChunk_add, Nat.zero_add, hTR_v33_0]
  exact hTR_v33_1
private theorem hPK_v33_0 : pluckerChunk 157 48 48 19 205 16 24 cML_v33 rIL_v33 600 40 213 0 0 = (734601, 14711499) := by decide +kernel
private theorem hPK_v33_1 : pluckerChunk 157 48 48 19 205 16 24 cML_v33 rIL_v33 600 40 173 734601 14711499 = (3051449, 93537544) := by decide +kernel
private theorem hPK_v33_2 : pluckerChunk 157 48 48 19 205 16 24 cML_v33 rIL_v33 600 40 133 3051449 93537544 = (4501849, 197704344) := by decide +kernel
private theorem hPK_v33_3 : pluckerChunk 157 48 48 19 205 16 24 cML_v33 rIL_v33 600 40 93 4501849 197704344 = (5000393, 251871569) := by decide +kernel
private theorem hPK_v33_4 : pluckerChunk 157 48 48 19 205 16 24 cML_v33 rIL_v33 600 40 53 5000393 251871569 = (5008069, 252961941) := by decide +kernel
private theorem hPK_v33_5 : pluckerChunk 157 48 48 19 205 16 24 cML_v33 rIL_v33 600 40 13 5008069 252961941 = (5008069, 252961941) := by decide +kernel
private theorem hPK_v33_6 : pluckerChunk 157 48 48 19 205 16 24 cML_v33 rIL_v33 600 13 0 5008069 252961941 = (5008069, 252961941) := by decide +kernel
private theorem hPK_v33 : pluckerUGFast 157 48 48 19 205 16 = (5008069, 252961941) := by
  apply pluckerUGFast_of_chunk hMF_v33 hsB_v33 hML_v33 hRL_v33
  rw [show 48 + 205 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_v33_0]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_v33_1]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_v33_2]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_v33_3]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_v33_4]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_v33_5]
  exact hPK_v33_6

theorem checked33_2031 : proved 2031 2600 device33 := by
  change skewCheck 2031 2600 8500000 19 ⟨115, 157, 48, 48, 19, 16, 152⟩ = true
  exact skewCheck_of_vals hTS_v33 hTR_v33 hPK_z33 hPK_v33 (by decide +kernel)

def device36 : Device := ⟨⟨65, 89, 26, 26, 10, 2, 131⟩, 8500000, 10⟩

private def cML_z36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_z36 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177]
private theorem hMF_z36 : cFastB 26 26 10 115 26 26 = 187 := by decide +kernel
private theorem hsB_z36 : Nat.sqrt 187 = 13 := by decide +kernel
private theorem hML_z36 : buildCMid 26 26 10 115 (nmin (89 + 1) 26) 0 = cML_z36 := by decide +kernel
private theorem hRL_z36 : buildRInf 10 187 200 1 = rIL_z36 := by decide +kernel
private theorem hPK_z36_0 : pluckerChunk 89 26 26 10 115 10 13 cML_z36 rIL_z36 187 40 101 0 0 = (264763, 4501242) := by decide +kernel
private theorem hPK_z36_1 : pluckerChunk 89 26 26 10 115 10 13 cML_z36 rIL_z36 187 40 61 264763 4501242 = (486743, 14078636) := by decide +kernel
private theorem hPK_z36_2 : pluckerChunk 89 26 26 10 115 10 13 cML_z36 rIL_z36 187 40 21 486743 14078636 = (496909, 14820104) := by decide +kernel
private theorem hPK_z36_3 : pluckerChunk 89 26 26 10 115 10 13 cML_z36 rIL_z36 187 21 0 496909 14820104 = (496909, 14820104) := by decide +kernel
private theorem hPK_z36 : pluckerUGFast 89 26 26 10 115 10 = (496909, 14820104) := by
  apply pluckerUGFast_of_chunk hMF_z36 hsB_z36 hML_z36 hRL_z36
  rw [show 26 + 115 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_z36_0]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_z36_1]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_z36_2]
  exact hPK_z36_3
private def cML_v36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_v36 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem hMF_v36 : cFastB 26 26 10 115 26 26 = 187 := by decide +kernel
private theorem hsB_v36 : Nat.sqrt 187 = 13 := by decide +kernel
private theorem hML_v36 : buildCMid 26 26 10 115 (nmin (89 + 1) 26) 0 = cML_v36 := by decide +kernel
private theorem hRL_v36 : buildRInf 2 187 200 1 = rIL_v36 := by decide +kernel
private theorem hTS_v36 : triStatsFast 89 26 26 10 = (14399, 731170, 235884) := by decide +kernel
private theorem hTR_v36_0 : triRankChunk 65 26 26 10 80 10 0 = 263295 := by decide +kernel
private theorem hTR_v36_1 : triRankChunk 65 26 26 10 10 0 263295 = 276110 := by decide +kernel
private theorem hTR_v36 : triRankFastB 65 89 26 26 10 = 276110 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_v36_0]
  exact hTR_v36_1
private theorem hPK_v36_0 : pluckerChunk 89 26 26 10 115 2 13 cML_v36 rIL_v36 187 40 101 0 0 = (304914, 2418881) := by decide +kernel
private theorem hPK_v36_1 : pluckerChunk 89 26 26 10 115 2 13 cML_v36 rIL_v36 187 40 61 304914 2418881 = (614348, 12447667) := by decide +kernel
private theorem hPK_v36_2 : pluckerChunk 89 26 26 10 115 2 13 cML_v36 rIL_v36 187 40 21 614348 12447667 = (660298, 15375405) := by decide +kernel
private theorem hPK_v36_3 : pluckerChunk 89 26 26 10 115 2 13 cML_v36 rIL_v36 187 21 0 660298 15375405 = (660298, 15375405) := by decide +kernel
private theorem hPK_v36 : pluckerUGFast 89 26 26 10 115 2 = (660298, 15375405) := by
  apply pluckerUGFast_of_chunk hMF_v36 hsB_v36 hML_v36 hRL_v36
  rw [show 26 + 115 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_v36_0]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_v36_1]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_v36_2]
  exact hPK_v36_3

theorem checked36_2031 : proved 2031 2600 device36 := by
  change skewCheck 2031 2600 8500000 10 ⟨65, 89, 26, 26, 10, 2, 131⟩ = true
  exact skewCheck_of_vals hTS_v36 hTR_v36 hPK_z36 hPK_v36 (by decide +kernel)

def device39 : Device := ⟨⟨53, 73, 21, 21, 7, 1, 521⟩, 8500000, 7⟩

private def cML_z39 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_z39 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112]
private theorem hMF_z39 : cFastB 21 21 7 94 21 21 = 120 := by decide +kernel
private theorem hsB_z39 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_z39 : buildCMid 21 21 7 94 (nmin (73 + 1) 21) 0 = cML_z39 := by decide +kernel
private theorem hRL_z39 : buildRInf 7 120 200 1 = rIL_z39 := by decide +kernel
private theorem hPK_z39_0 : pluckerChunk 73 21 21 7 94 7 10 cML_z39 rIL_z39 120 40 75 0 0 = (153386, 2399572) := by decide +kernel
private theorem hPK_z39_1 : pluckerChunk 73 21 21 7 94 7 10 cML_z39 rIL_z39 120 40 35 153386 2399572 = (226077, 5377179) := by decide +kernel
private theorem hPK_z39_2 : pluckerChunk 73 21 21 7 94 7 10 cML_z39 rIL_z39 120 35 0 226077 5377179 = (226077, 5377179) := by decide +kernel
private theorem hPK_z39 : pluckerUGFast 73 21 21 7 94 7 = (226077, 5377179) := by
  apply pluckerUGFast_of_chunk hMF_z39 hsB_z39 hML_z39 hRL_z39
  rw [show 21 + 94 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_z39_0]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_z39_1]
  exact hPK_z39_2
private def cML_v39 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_v39 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem hMF_v39 : cFastB 21 21 7 94 21 21 = 120 := by decide +kernel
private theorem hsB_v39 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_v39 : buildCMid 21 21 7 94 (nmin (73 + 1) 21) 0 = cML_v39 := by decide +kernel
private theorem hRL_v39 : buildRInf 1 120 200 1 = rIL_v39 := by decide +kernel
private theorem hTS_v39 : triStatsFast 73 21 21 7 = (7620, 316700, 98476) := by decide +kernel
private theorem hTR_v39_0 : triRankChunk 53 21 21 7 74 0 0 = 119024 := by decide +kernel
private theorem hTR_v39 : triRankFastB 53 73 21 21 7 = 119024 := by
  apply triRankFastB_of_chunk
  exact hTR_v39_0
private theorem hPK_v39_0 : pluckerChunk 73 21 21 7 94 1 10 cML_v39 rIL_v39 120 40 75 0 0 = (178206, 1475422) := by decide +kernel
private theorem hPK_v39_1 : pluckerChunk 73 21 21 7 94 1 10 cML_v39 rIL_v39 120 40 35 178206 1475422 = (294152, 5405190) := by decide +kernel
private theorem hPK_v39_2 : pluckerChunk 73 21 21 7 94 1 10 cML_v39 rIL_v39 120 35 0 294152 5405190 = (296409, 5546557) := by decide +kernel
private theorem hPK_v39 : pluckerUGFast 73 21 21 7 94 1 = (296409, 5546557) := by
  apply pluckerUGFast_of_chunk hMF_v39 hsB_v39 hML_v39 hRL_v39
  rw [show 21 + 94 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_v39_0]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_v39_1]
  exact hPK_v39_2

theorem checked39_2031 : proved 2031 2600 device39 := by
  change skewCheck 2031 2600 8500000 7 ⟨53, 73, 21, 21, 7, 1, 521⟩ = true
  exact skewCheck_of_vals hTS_v39 hTR_v39 hPK_z39 hPK_v39 (by decide +kernel)


end Koala7039.Projection
