import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet16 : Device := ⟨⟨107, 147, 41, 41, 17, 24, 337⟩, 25000000, 17⟩

private def cML_z16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_z16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441]
private theorem hMF_z16 : cFastB 41 41 17 188 41 41 = 450 := by decide +kernel
private theorem hsB_z16 : Nat.sqrt 450 = 21 := by decide +kernel
private theorem hML_z16 : buildCMid 41 41 17 188 (nmin (147 + 1) 41) 0 = cML_z16 := by decide +kernel
private theorem hRL_z16 : buildRInf 17 450 200 1 = rIL_z16 := by decide +kernel
private theorem hPK_z16_0 : pluckerChunk 147 41 41 17 188 17 21 cML_z16 rIL_z16 450 40 189 0 0 = (667628, 14054797) := by decide +kernel
private theorem hPK_z16_1 : pluckerChunk 147 41 41 17 188 17 21 cML_z16 rIL_z16 450 40 149 667628 14054797 = (2221998, 75903701) := by decide +kernel
private theorem hPK_z16_2 : pluckerChunk 147 41 41 17 188 17 21 cML_z16 rIL_z16 450 40 109 2221998 75903701 = (3058478, 141673161) := by decide +kernel
private theorem hPK_z16_3 : pluckerChunk 147 41 41 17 188 17 21 cML_z16 rIL_z16 450 40 69 3058478 141673161 = (3224061, 160246063) := by decide +kernel
private theorem hPK_z16_4 : pluckerChunk 147 41 41 17 188 17 21 cML_z16 rIL_z16 450 40 29 3224061 160246063 = (3224061, 160246063) := by decide +kernel
private theorem hPK_z16_5 : pluckerChunk 147 41 41 17 188 17 21 cML_z16 rIL_z16 450 29 0 3224061 160246063 = (3224061, 160246063) := by decide +kernel
private theorem hPK_z16 : pluckerUGFast 147 41 41 17 188 17 = (3224061, 160246063) := by
  apply pluckerUGFast_of_chunk hMF_z16 hsB_z16 hML_z16 hRL_z16
  rw [show 41 + 188 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_z16_0]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_z16_1]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_z16_2]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_z16_3]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_z16_4]
  exact hPK_z16_5
private def cML_v16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_v16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432]
private theorem hMF_v16 : cFastB 41 41 17 188 41 41 = 450 := by decide +kernel
private theorem hsB_v16 : Nat.sqrt 450 = 21 := by decide +kernel
private theorem hML_v16 : buildCMid 41 41 17 188 (nmin (147 + 1) 41) 0 = cML_v16 := by decide +kernel
private theorem hRL_v16 : buildRInf 24 450 200 1 = rIL_v16 := by decide +kernel
private theorem hTS_v16 : triStatsFast 147 41 41 17 = (57375, 4787400, 1504815) := by decide +kernel
private theorem hTR_v16_0 : triRankChunk 107 41 41 17 80 68 0 = 437528 := by decide +kernel
private theorem hTR_v16_1 : triRankChunk 107 41 41 17 68 0 437528 = 1807254 := by decide +kernel
private theorem hTR_v16 : triRankFastB 107 147 41 41 17 = 1807254 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_v16_0]
  exact hTR_v16_1
private theorem hPK_v16_0 : pluckerChunk 147 41 41 17 188 24 21 cML_v16 rIL_v16 450 40 189 0 0 = (626069, 17564828) := by decide +kernel
private theorem hPK_v16_1 : pluckerChunk 147 41 41 17 188 24 21 cML_v16 rIL_v16 450 40 149 626069 17564828 = (2052160, 84327760) := by decide +kernel
private theorem hPK_v16_2 : pluckerChunk 147 41 41 17 188 24 21 cML_v16 rIL_v16 450 40 109 2052160 84327760 = (2760040, 144751900) := by decide +kernel
private theorem hPK_v16_3 : pluckerChunk 147 41 41 17 188 24 21 cML_v16 rIL_v16 450 40 69 2760040 144751900 = (2851570, 155519559) := by decide +kernel
private theorem hPK_v16_4 : pluckerChunk 147 41 41 17 188 24 21 cML_v16 rIL_v16 450 40 29 2851570 155519559 = (2851570, 155519559) := by decide +kernel
private theorem hPK_v16_5 : pluckerChunk 147 41 41 17 188 24 21 cML_v16 rIL_v16 450 29 0 2851570 155519559 = (2851570, 155519559) := by decide +kernel
private theorem hPK_v16 : pluckerUGFast 147 41 41 17 188 24 = (2851570, 155519559) := by
  apply pluckerUGFast_of_chunk hMF_v16 hsB_v16 hML_v16 hRL_v16
  rw [show 41 + 188 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_v16_0]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_v16_1]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_v16_2]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_v16_3]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_v16_4]
  exact hPK_v16_5

theorem entry16_2751 : proved 2751 2900 sheet16 := by
  change skewCheck 2751 2900 25000000 17 ⟨107, 147, 41, 41, 17, 24, 337⟩ = true
  exact skewCheck_of_vals hTS_v16 hTR_v16 hPK_z16 hPK_v16 (by decide +kernel)

def sheet44 : Device := ⟨⟨79, 108, 31, 31, 11, 10, 142⟩, 8500000, 11⟩

private def cML_z44 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_z44 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem hMF_z44 : cFastB 31 31 11 139 31 31 = 252 := by decide +kernel
private theorem hsB_z44 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_z44 : buildCMid 31 31 11 139 (nmin (108 + 1) 31) 0 = cML_z44 := by decide +kernel
private theorem hRL_z44 : buildRInf 11 252 200 1 = rIL_z44 := by decide +kernel
private theorem hPK_z44_0 : pluckerChunk 108 31 31 11 139 11 15 cML_z44 rIL_z44 252 40 130 0 0 = (401979, 6673782) := by decide +kernel
private theorem hPK_z44_1 : pluckerChunk 108 31 31 11 139 11 15 cML_z44 rIL_z44 252 40 90 401979 6673782 = (900659, 27422742) := by decide +kernel
private theorem hPK_z44_2 : pluckerChunk 108 31 31 11 139 11 15 cML_z44 rIL_z44 252 40 50 900659 27422742 = (1012754, 35850298) := by decide +kernel
private theorem hPK_z44_3 : pluckerChunk 108 31 31 11 139 11 15 cML_z44 rIL_z44 252 40 10 1012754 35850298 = (1012754, 35850298) := by decide +kernel
private theorem hPK_z44_4 : pluckerChunk 108 31 31 11 139 11 15 cML_z44 rIL_z44 252 10 0 1012754 35850298 = (1012754, 35850298) := by decide +kernel
private theorem hPK_z44 : pluckerUGFast 108 31 31 11 139 11 = (1012754, 35850298) := by
  apply pluckerUGFast_of_chunk hMF_z44 hsB_z44 hML_z44 hRL_z44
  rw [show 31 + 139 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_z44_0]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_z44_1]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_z44_2]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_z44_3]
  exact hPK_z44_4
private def cML_v44 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_v44 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235]
private theorem hMF_v44 : cFastB 31 31 11 139 31 31 = 252 := by decide +kernel
private theorem hsB_v44 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_v44 : buildCMid 31 31 11 139 (nmin (108 + 1) 31) 0 = cML_v44 := by decide +kernel
private theorem hRL_v44 : buildRInf 10 252 200 1 = rIL_v44 := by decide +kernel
private theorem hTS_v44 : triStatsFast 108 31 31 11 = (23562, 1448832, 455818) := by decide +kernel
private theorem hTR_v44_0 : triRankChunk 79 31 31 11 80 29 0 = 349876 := by decide +kernel
private theorem hTR_v44_1 : triRankChunk 79 31 31 11 29 0 349876 = 550961 := by decide +kernel
private theorem hTR_v44 : triRankFastB 79 108 31 31 11 = 550961 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_v44_0]
  exact hTR_v44_1
private theorem hPK_v44_0 : pluckerChunk 108 31 31 11 139 10 15 cML_v44 rIL_v44 252 40 130 0 0 = (407257, 6339646) := by decide +kernel
private theorem hPK_v44_1 : pluckerChunk 108 31 31 11 139 10 15 cML_v44 rIL_v44 252 40 90 407257 6339646 = (917457, 27006846) := by decide +kernel
private theorem hPK_v44_2 : pluckerChunk 108 31 31 11 139 10 15 cML_v44 rIL_v44 252 40 50 917457 27006846 = (1038353, 35997047) := by decide +kernel
private theorem hPK_v44_3 : pluckerChunk 108 31 31 11 139 10 15 cML_v44 rIL_v44 252 40 10 1038353 35997047 = (1038353, 35997047) := by decide +kernel
private theorem hPK_v44_4 : pluckerChunk 108 31 31 11 139 10 15 cML_v44 rIL_v44 252 10 0 1038353 35997047 = (1038353, 35997047) := by decide +kernel
private theorem hPK_v44 : pluckerUGFast 108 31 31 11 139 10 = (1038353, 35997047) := by
  apply pluckerUGFast_of_chunk hMF_v44 hsB_v44 hML_v44 hRL_v44
  rw [show 31 + 139 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_v44_0]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_v44_1]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_v44_2]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_v44_3]
  exact hPK_v44_4

theorem entry44_3201 : proved 3201 3429 sheet44 := by
  change skewCheck 3201 3429 8500000 11 ⟨79, 108, 31, 31, 11, 10, 142⟩ = true
  exact skewCheck_of_vals hTS_v44 hTR_v44 hPK_z44 hPK_v44 (by decide +kernel)

def sheet72 : Device := ⟨⟨71, 97, 29, 29, 11, 3, 146⟩, 8500000, 11⟩

private def cML_z72 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 173, 183, 192, 200, 207, 213, 218, 222, 225, 227]
private def rIL_z72 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222]
private theorem hMF_z72 : cFastB 29 29 11 126 29 29 = 228 := by decide +kernel
private theorem hsB_z72 : Nat.sqrt 228 = 15 := by decide +kernel
private theorem hML_z72 : buildCMid 29 29 11 126 (nmin (97 + 1) 29) 0 = cML_z72 := by decide +kernel
private theorem hRL_z72 : buildRInf 11 228 200 1 = rIL_z72 := by decide +kernel
private theorem hPK_z72_0 : pluckerChunk 97 29 29 11 126 11 15 cML_z72 rIL_z72 228 40 115 0 0 = (330446, 5648438) := by decide +kernel
private theorem hPK_z72_1 : pluckerChunk 97 29 29 11 126 11 15 cML_z72 rIL_z72 228 40 75 330446 5648438 = (675166, 20292518) := by decide +kernel
private theorem hPK_z72_2 : pluckerChunk 97 29 29 11 126 11 15 cML_z72 rIL_z72 228 40 35 675166 20292518 = (713385, 23099380) := by decide +kernel
private theorem hPK_z72_3 : pluckerChunk 97 29 29 11 126 11 15 cML_z72 rIL_z72 228 35 0 713385 23099380 = (713385, 23099380) := by decide +kernel
private theorem hPK_z72 : pluckerUGFast 97 29 29 11 126 11 = (713385, 23099380) := by
  apply pluckerUGFast_of_chunk hMF_z72 hsB_z72 hML_z72 hRL_z72
  rw [show 29 + 126 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_z72_0]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_z72_1]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_z72_2]
  exact hPK_z72_3
private def cML_v72 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 173, 183, 192, 200, 207, 213, 218, 222, 225, 227]
private def rIL_v72 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222]
private theorem hMF_v72 : cFastB 29 29 11 126 29 29 = 228 := by decide +kernel
private theorem hsB_v72 : Nat.sqrt 228 = 15 := by decide +kernel
private theorem hML_v72 : buildCMid 29 29 11 126 (nmin (97 + 1) 29) 0 = cML_v72 := by decide +kernel
private theorem hRL_v72 : buildRInf 3 228 200 1 = rIL_v72 := by decide +kernel
private theorem hTS_v72 : triStatsFast 97 29 29 11 = (19038, 1056590, 347322) := by decide +kernel
private theorem hTR_v72_0 : triRankChunk 71 29 29 11 80 18 0 = 334653 := by decide +kernel
private theorem hTR_v72_1 : triRankChunk 71 29 29 11 18 0 334653 = 397964 := by decide +kernel
private theorem hTR_v72 : triRankFastB 71 97 29 29 11 = 397964 := by
  apply triRankFastB_of_chunk
  rw [show 97 + 1 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_v72_0]
  exact hTR_v72_1
private theorem hPK_v72_0 : pluckerChunk 97 29 29 11 126 3 15 cML_v72 rIL_v72 228 40 115 0 0 = (373069, 3134998) := by decide +kernel
private theorem hPK_v72_1 : pluckerChunk 97 29 29 11 126 3 15 cML_v72 rIL_v72 228 40 75 373069 3134998 = (820723, 17352421) := by decide +kernel
private theorem hPK_v72_2 : pluckerChunk 97 29 29 11 126 3 15 cML_v72 rIL_v72 228 40 35 820723 17352421 = (921848, 23928009) := by decide +kernel
private theorem hPK_v72_3 : pluckerChunk 97 29 29 11 126 3 15 cML_v72 rIL_v72 228 35 0 921848 23928009 = (921848, 23928009) := by decide +kernel
private theorem hPK_v72 : pluckerUGFast 97 29 29 11 126 3 = (921848, 23928009) := by
  apply pluckerUGFast_of_chunk hMF_v72 hsB_v72 hML_v72 hRL_v72
  rw [show 29 + 126 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_v72_0]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_v72_1]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_v72_2]
  exact hPK_v72_3

theorem entry72_2031 : proved 2031 2340 sheet72 := by
  change skewCheck 2031 2340 8500000 11 ⟨71, 97, 29, 29, 11, 3, 146⟩ = true
  exact skewCheck_of_vals hTS_v72 hTR_v72 hPK_z72 hPK_v72 (by decide +kernel)

def sheet100 : Device := ⟨⟨62, 85, 24, 24, 8, 4, 129⟩, 8500000, 8⟩

private def cML_z100 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 125, 132, 138, 143, 147, 150, 152]
private def rIL_z100 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148]
private theorem hMF_z100 : cFastB 24 24 8 109 24 24 = 153 := by decide +kernel
private theorem hsB_z100 : Nat.sqrt 153 = 12 := by decide +kernel
private theorem hML_z100 : buildCMid 24 24 8 109 (nmin (85 + 1) 24) 0 = cML_z100 := by decide +kernel
private theorem hRL_z100 : buildRInf 8 153 200 1 = rIL_z100 := by decide +kernel
private theorem hPK_z100_0 : pluckerChunk 85 24 24 8 109 8 12 cML_z100 rIL_z100 153 40 93 0 0 = (223670, 3520545) := by decide +kernel
private theorem hPK_z100_1 : pluckerChunk 85 24 24 8 109 8 12 cML_z100 rIL_z100 153 40 53 223670 3520545 = (387535, 10495964) := by decide +kernel
private theorem hPK_z100_2 : pluckerChunk 85 24 24 8 109 8 12 cML_z100 rIL_z100 153 40 13 387535 10495964 = (392046, 10821735) := by decide +kernel
private theorem hPK_z100_3 : pluckerChunk 85 24 24 8 109 8 12 cML_z100 rIL_z100 153 13 0 392046 10821735 = (392046, 10821735) := by decide +kernel
private theorem hPK_z100 : pluckerUGFast 85 24 24 8 109 8 = (392046, 10821735) := by
  apply pluckerUGFast_of_chunk hMF_z100 hsB_z100 hML_z100 hRL_z100
  rw [show 24 + 109 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_z100_0]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_z100_1]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_z100_2]
  exact hPK_z100_3
private def cML_v100 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 125, 132, 138, 143, 147, 150, 152]
private def rIL_v100 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152]
private theorem hMF_v100 : cFastB 24 24 8 109 24 24 = 153 := by decide +kernel
private theorem hsB_v100 : Nat.sqrt 153 = 12 := by decide +kernel
private theorem hML_v100 : buildCMid 24 24 8 109 (nmin (85 + 1) 24) 0 = cML_v100 := by decide +kernel
private theorem hRL_v100 : buildRInf 4 153 200 1 = rIL_v100 := by decide +kernel
private theorem hTS_v100 : triStatsFast 85 24 24 8 = (11322, 546771, 167580) := by decide +kernel
private theorem hTR_v100_0 : triRankChunk 62 24 24 8 80 6 0 = 205043 := by decide +kernel
private theorem hTR_v100_1 : triRankChunk 62 24 24 8 6 0 205043 = 208305 := by decide +kernel
private theorem hTR_v100 : triRankFastB 62 85 24 24 8 = 208305 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_v100_0]
  exact hTR_v100_1
private theorem hPK_v100_0 : pluckerChunk 85 24 24 8 109 4 12 cML_v100 rIL_v100 153 40 93 0 0 = (241207, 2709049) := by decide +kernel
private theorem hPK_v100_1 : pluckerChunk 85 24 24 8 109 4 12 cML_v100 rIL_v100 153 40 53 241207 2709049 = (437787, 10155469) := by decide +kernel
private theorem hPK_v100_2 : pluckerChunk 85 24 24 8 109 4 12 cML_v100 rIL_v100 153 40 13 437787 10155469 = (450602, 11021547) := by decide +kernel
private theorem hPK_v100_3 : pluckerChunk 85 24 24 8 109 4 12 cML_v100 rIL_v100 153 13 0 450602 11021547 = (450602, 11021547) := by decide +kernel
private theorem hPK_v100 : pluckerUGFast 85 24 24 8 109 4 = (450602, 11021547) := by
  apply pluckerUGFast_of_chunk hMF_v100 hsB_v100 hML_v100 hRL_v100
  rw [show 24 + 109 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_v100_0]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_v100_1]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_v100_2]
  exact hPK_v100_3

theorem entry100_2901 : proved 2901 3200 sheet100 := by
  change skewCheck 2901 3200 8500000 8 ⟨62, 85, 24, 24, 8, 4, 129⟩ = true
  exact skewCheck_of_vals hTS_v100 hTR_v100 hPK_z100 hPK_v100 (by decide +kernel)

def sheet128 : Device := ⟨⟨54, 74, 21, 21, 8, 14, 160⟩, 229, 0⟩

private def cML_z128 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_z128 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem hMF_z128 : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem hsB_z128 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem hML_z128 : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_z128 := by decide +kernel
private theorem hRL_z128 : buildRInf 0 126 200 1 = rIL_z128 := by decide +kernel
private theorem hPK_z128_0 : pluckerChunk 74 21 21 8 95 0 11 cML_z128 rIL_z128 126 40 76 0 0 = (194642, 1284912) := by decide +kernel
private theorem hPK_z128_1 : pluckerChunk 74 21 21 8 95 0 11 cML_z128 rIL_z128 126 40 36 194642 1284912 = (335767, 5753749) := by decide +kernel
private theorem hPK_z128_2 : pluckerChunk 74 21 21 8 95 0 11 cML_z128 rIL_z128 126 36 0 335767 5753749 = (341491, 6099219) := by decide +kernel
private theorem hPK_z128 : pluckerUGFast 74 21 21 8 95 0 = (341491, 6099219) := by
  apply pluckerUGFast_of_chunk hMF_z128 hsB_z128 hML_z128 hRL_z128
  rw [show 21 + 95 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_z128_0]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_z128_1]
  exact hPK_z128_2
private def cML_v128 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_v128 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem hMF_v128 : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem hsB_v128 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem hML_v128 : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_v128 := by decide +kernel
private theorem hRL_v128 : buildRInf 14 126 200 1 = rIL_v128 := by decide +kernel
private theorem hTS_v128 : triStatsFast 74 21 21 8 = (8127, 341922, 107214) := by decide +kernel
private theorem hTR_v128_0 : triRankChunk 54 21 21 8 75 0 0 = 130311 := by decide +kernel
private theorem hTR_v128 : triRankFastB 54 74 21 21 8 = 130311 := by
  apply triRankFastB_of_chunk
  exact hTR_v128_0
private theorem hPK_v128_0 : pluckerChunk 74 21 21 8 95 14 11 cML_v128 rIL_v128 126 40 76 0 0 = (139285, 3142218) := by decide +kernel
private theorem hPK_v128_1 : pluckerChunk 74 21 21 8 95 14 11 cML_v128 rIL_v128 126 40 36 139285 3142218 = (191461, 5546578) := by decide +kernel
private theorem hPK_v128_2 : pluckerChunk 74 21 21 8 95 14 11 cML_v128 rIL_v128 126 36 0 191461 5546578 = (191461, 5546578) := by decide +kernel
private theorem hPK_v128 : pluckerUGFast 74 21 21 8 95 14 = (191461, 5546578) := by
  apply pluckerUGFast_of_chunk hMF_v128 hsB_v128 hML_v128 hRL_v128
  rw [show 21 + 95 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_v128_0]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_v128_1]
  exact hPK_v128_2

theorem entry128_3201 : proved 3201 3429 sheet128 := by
  change skewCheck 3201 3429 229 0 ⟨54, 74, 21, 21, 8, 14, 160⟩ = true
  exact skewCheck_of_vals hTS_v128 hTR_v128 hPK_z128 hPK_v128 (by decide +kernel)

def sheet156 : Device := ⟨⟨45, 62, 17, 17, 6, 1, 103⟩, 8500000, 6⟩

private def cML_z156 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_z156 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81]
private theorem hMF_z156 : cFastB 17 17 6 79 17 17 = 84 := by decide +kernel
private theorem hsB_z156 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_z156 : buildCMid 17 17 6 79 (nmin (62 + 1) 17) 0 = cML_z156 := by decide +kernel
private theorem hRL_z156 : buildRInf 6 84 200 1 = rIL_z156 := by decide +kernel
private theorem hPK_z156_0 : pluckerChunk 62 17 17 6 79 6 9 cML_z156 rIL_z156 84 40 56 0 0 = (92382, 1458045) := by decide +kernel
private theorem hPK_z156_1 : pluckerChunk 62 17 17 6 79 6 9 cML_z156 rIL_z156 84 40 16 92382 1458045 = (115287, 2364827) := by decide +kernel
private theorem hPK_z156_2 : pluckerChunk 62 17 17 6 79 6 9 cML_z156 rIL_z156 84 16 0 115287 2364827 = (115287, 2364827) := by decide +kernel
private theorem hPK_z156 : pluckerUGFast 62 17 17 6 79 6 = (115287, 2364827) := by
  apply pluckerUGFast_of_chunk hMF_z156 hsB_z156 hML_z156 hRL_z156
  rw [show 17 + 79 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_z156_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_z156_1]
  exact hPK_z156_2
private def cML_v156 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_v156 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem hMF_v156 : cFastB 17 17 6 79 17 17 = 84 := by decide +kernel
private theorem hsB_v156 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_v156 : buildCMid 17 17 6 79 (nmin (62 + 1) 17) 0 = cML_v156 := by decide +kernel
private theorem hRL_v156 : buildRInf 1 84 200 1 = rIL_v156 := by decide +kernel
private theorem hTS_v156 : triStatsFast 62 17 17 6 = (4578, 160706, 48258) := by decide +kernel
private theorem hTR_v156_0 : triRankChunk 45 17 17 6 63 0 0 = 61306 := by decide +kernel
private theorem hTR_v156 : triRankFastB 45 62 17 17 6 = 61306 := by
  apply triRankFastB_of_chunk
  exact hTR_v156_0
private theorem hPK_v156_0 : pluckerChunk 62 17 17 6 79 1 9 cML_v156 rIL_v156 84 40 56 0 0 = (108703, 1046240) := by decide +kernel
private theorem hPK_v156_1 : pluckerChunk 62 17 17 6 79 1 9 cML_v156 rIL_v156 84 40 16 108703 1046240 = (149274, 2437113) := by decide +kernel
private theorem hPK_v156_2 : pluckerChunk 62 17 17 6 79 1 9 cML_v156 rIL_v156 84 16 0 149274 2437113 = (149274, 2437113) := by decide +kernel
private theorem hPK_v156 : pluckerUGFast 62 17 17 6 79 1 = (149274, 2437113) := by
  apply pluckerUGFast_of_chunk hMF_v156 hsB_v156 hML_v156 hRL_v156
  rw [show 17 + 79 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_v156_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_v156_1]
  exact hPK_v156_2

theorem entry156_3201 : proved 3201 3429 sheet156 := by
  change skewCheck 3201 3429 8500000 6 ⟨45, 62, 17, 17, 6, 1, 103⟩ = true
  exact skewCheck_of_vals hTS_v156 hTR_v156 hPK_z156 hPK_v156 (by decide +kernel)

def sheet184 : Device := ⟨⟨38, 52, 15, 15, 6, 2, 86⟩, 229, 0⟩

private def cML_z184 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_z184 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_z184 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem hsB_z184 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_z184 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_z184 := by decide +kernel
private theorem hRL_z184 : buildRInf 0 70 200 1 = rIL_z184 := by decide +kernel
private theorem hPK_z184_0 : pluckerChunk 52 15 15 6 67 0 8 cML_z184 rIL_z184 70 40 42 0 0 = (76521, 645833) := by decide +kernel
private theorem hPK_z184_1 : pluckerChunk 52 15 15 6 67 0 8 cML_z184 rIL_z184 70 40 2 76521 645833 = (94281, 1196578) := by decide +kernel
private theorem hPK_z184_2 : pluckerChunk 52 15 15 6 67 0 8 cML_z184 rIL_z184 70 2 0 94281 1196578 = (94281, 1196578) := by decide +kernel
private theorem hPK_z184 : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := by
  apply pluckerUGFast_of_chunk hMF_z184 hsB_z184 hML_z184 hRL_z184
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z184_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z184_1]
  exact hPK_z184_2
private def cML_v184 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_v184 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63]
private theorem hMF_v184 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem hsB_v184 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_v184 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_v184 := by decide +kernel
private theorem hRL_v184 : buildRInf 2 70 200 1 = rIL_v184 := by decide +kernel
private theorem hTS_v184 : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel
private theorem hTR_v184_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
private theorem hTR_v184 : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact hTR_v184_0
private theorem hPK_v184_0 : pluckerChunk 52 15 15 6 67 2 8 cML_v184 rIL_v184 70 40 42 0 0 = (69109, 790444) := by decide +kernel
private theorem hPK_v184_1 : pluckerChunk 52 15 15 6 67 2 8 cML_v184 rIL_v184 70 40 2 69109 790444 = (80657, 1183604) := by decide +kernel
private theorem hPK_v184_2 : pluckerChunk 52 15 15 6 67 2 8 cML_v184 rIL_v184 70 2 0 80657 1183604 = (80657, 1183604) := by decide +kernel
private theorem hPK_v184 : pluckerUGFast 52 15 15 6 67 2 = (80657, 1183604) := by
  apply pluckerUGFast_of_chunk hMF_v184 hsB_v184 hML_v184 hRL_v184
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v184_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v184_1]
  exact hPK_v184_2

theorem entry184_2751 : proved 2751 2900 sheet184 := by
  change skewCheck 2751 2900 229 0 ⟨38, 52, 15, 15, 6, 2, 86⟩ = true
  exact skewCheck_of_vals hTS_v184 hTR_v184 hPK_z184 hPK_v184 (by decide +kernel)

def sheet212 : Device := ⟨⟨32, 44, 11, 11, 3, 0, 271⟩, 319, 0⟩

private def cML_z212 : List ℕ := [1, 3, 6, 10, 14, 18, 22, 26, 30, 33, 35]
private def rIL_z212 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem hMF_z212 : cFastB 11 11 3 55 11 11 = 36 := by decide +kernel
private theorem hsB_z212 : Nat.sqrt 36 = 6 := by decide +kernel
private theorem hML_z212 : buildCMid 11 11 3 55 (nmin (44 + 1) 11) 0 = cML_z212 := by decide +kernel
private theorem hRL_z212 : buildRInf 0 36 200 1 = rIL_z212 := by decide +kernel
private theorem hPK_z212_0 : pluckerChunk 44 11 11 3 55 0 6 cML_z212 rIL_z212 36 40 26 0 0 = (32471, 319969) := by decide +kernel
private theorem hPK_z212_1 : pluckerChunk 44 11 11 3 55 0 6 cML_z212 rIL_z212 36 26 0 32471 319969 = (34796, 395750) := by decide +kernel
private theorem hPK_z212 : pluckerUGFast 44 11 11 3 55 0 = (34796, 395750) := by
  apply pluckerUGFast_of_chunk hMF_z212 hsB_z212 hML_z212 hRL_z212
  rw [show 11 + 55 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_z212_0]
  exact hPK_z212_1
private def cML_v212 : List ℕ := [1, 3, 6, 10, 14, 18, 22, 26, 30, 33, 35]
private def rIL_v212 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem hMF_v212 : cFastB 11 11 3 55 11 11 = 36 := by decide +kernel
private theorem hsB_v212 : Nat.sqrt 36 = 6 := by decide +kernel
private theorem hML_v212 : buildCMid 11 11 3 55 (nmin (44 + 1) 11) 0 = cML_v212 := by decide +kernel
private theorem hRL_v212 : buildRInf 0 36 200 1 = rIL_v212 := by decide +kernel
private theorem hTS_v212 : triStatsFast 44 11 11 3 = (1422, 35052, 9274) := by decide +kernel
private theorem hTR_v212_0 : triRankChunk 32 11 11 3 45 0 0 = 13900 := by decide +kernel
private theorem hTR_v212 : triRankFastB 32 44 11 11 3 = 13900 := by
  apply triRankFastB_of_chunk
  exact hTR_v212_0
private theorem hPK_v212_0 : pluckerChunk 44 11 11 3 55 0 6 cML_v212 rIL_v212 36 40 26 0 0 = (32471, 319969) := by decide +kernel
private theorem hPK_v212_1 : pluckerChunk 44 11 11 3 55 0 6 cML_v212 rIL_v212 36 26 0 32471 319969 = (34796, 395750) := by decide +kernel
private theorem hPK_v212 : pluckerUGFast 44 11 11 3 55 0 = (34796, 395750) := by
  apply pluckerUGFast_of_chunk hMF_v212 hsB_v212 hML_v212 hRL_v212
  rw [show 11 + 55 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_v212_0]
  exact hPK_v212_1

theorem entry212_2901 : proved 2901 3200 sheet212 := by
  change skewCheck 2901 3200 319 0 ⟨32, 44, 11, 11, 3, 0, 271⟩ = true
  exact skewCheck_of_vals hTS_v212 hTR_v212 hPK_z212 hPK_v212 (by decide +kernel)


end Koala7039.Projection.Cases
