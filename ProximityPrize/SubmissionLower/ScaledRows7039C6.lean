import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet6 : Device := ⟨⟨158, 216, 65, 65, 26, 91, 610⟩, 499, 4⟩

private def cML_z6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 675, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_z6 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059]
private theorem hMF_z6 : cFastB 65 65 26 281 65 65 = 1080 := by decide +kernel
private theorem hsB_z6 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_z6 : buildCMid 65 65 26 281 (nmin (216 + 1) 65) 0 = cML_z6 := by decide +kernel
private theorem hRL_z6 : buildRInf 4 1080 200 1 = rIL_z6 := by decide +kernel
private theorem hPK_z6_0 : pluckerChunk 216 65 65 26 281 4 32 cML_z6 rIL_z6 1080 40 306 0 0 = (1157051, 9264456) := by decide +kernel
private theorem hPK_z6_1 : pluckerChunk 216 65 65 26 281 4 32 cML_z6 rIL_z6 1080 40 266 1157051 9264456 = (7178940, 90377917) := by decide +kernel
private theorem hPK_z6_2 : pluckerChunk 216 65 65 26 281 4 32 cML_z6 rIL_z6 1080 40 226 7178940 90377917 = (13538843, 323073848) := by decide +kernel
private theorem hPK_z6_3 : pluckerChunk 216 65 65 26 281 4 32 cML_z6 rIL_z6 1080 40 186 13538843 323073848 = (18224163, 673159528) := by decide +kernel
private theorem hPK_z6_4 : pluckerChunk 216 65 65 26 281 4 32 cML_z6 rIL_z6 1080 40 146 18224163 673159528 = (21181483, 1010134808) := by decide +kernel
private theorem hPK_z6_5 : pluckerChunk 216 65 65 26 281 4 32 cML_z6 rIL_z6 1080 40 106 21181483 1010134808 = (22436569, 1200212186) := by decide +kernel
private theorem hPK_z6_6 : pluckerChunk 216 65 65 26 281 4 32 cML_z6 rIL_z6 1080 40 66 22436569 1200212186 = (22565019, 1223886526) := by decide +kernel
private theorem hPK_z6_7 : pluckerChunk 216 65 65 26 281 4 32 cML_z6 rIL_z6 1080 40 26 22565019 1223886526 = (22565019, 1223886526) := by decide +kernel
private theorem hPK_z6_8 : pluckerChunk 216 65 65 26 281 4 32 cML_z6 rIL_z6 1080 26 0 22565019 1223886526 = (22565019, 1223886526) := by decide +kernel
private theorem hPK_z6 : pluckerUGFast 216 65 65 26 281 4 = (22565019, 1223886526) := by
  apply pluckerUGFast_of_chunk hMF_z6 hsB_z6 hML_z6 hRL_z6
  rw [show 65 + 281 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_0]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_1]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_2]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_3]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_4]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_5]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_6]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_7]
  exact hPK_z6_8
private def cML_v6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 675, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_v6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem hMF_v6 : cFastB 65 65 26 281 65 65 = 1080 := by decide +kernel
private theorem hsB_v6 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_v6 : buildCMid 65 65 26 281 (nmin (216 + 1) 65) 0 = cML_v6 := by decide +kernel
private theorem hRL_v6 : buildRInf 91 1080 200 1 = rIL_v6 := by decide +kernel
private theorem hTS_v6 : triStatsFast 216 65 65 26 = (199260, 24653340, 8252478) := by decide +kernel
private theorem hTR_v6_0 : triRankChunk 158 65 65 26 80 137 0 = 696948 := by decide +kernel
private theorem hTR_v6_1 : triRankChunk 158 65 65 26 80 57 696948 = 6056778 := by decide +kernel
private theorem hTR_v6_2 : triRankChunk 158 65 65 26 57 0 6056778 = 9183228 := by decide +kernel
private theorem hTR_v6 : triRankFastB 158 216 65 65 26 = 9183228 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_1]
  exact hTR_v6_2
private theorem hPK_v6_0 : pluckerChunk 216 65 65 26 281 91 32 cML_v6 rIL_v6 1080 40 306 0 0 = (639401, 60765150) := by decide +kernel
private theorem hPK_v6_1 : pluckerChunk 216 65 65 26 281 91 32 cML_v6 rIL_v6 1080 40 266 639401 60765150 = (3595948, 362377834) := by decide +kernel
private theorem hPK_v6_2 : pluckerChunk 216 65 65 26 281 91 32 cML_v6 rIL_v6 1080 40 226 3595948 362377834 = (5768508, 650653953) := by decide +kernel
private theorem hPK_v6_3 : pluckerChunk 216 65 65 26 281 91 32 cML_v6 rIL_v6 1080 40 186 5768508 650653953 = (6306857, 741668637) := by decide +kernel
private theorem hPK_v6_4 : pluckerChunk 216 65 65 26 281 91 32 cML_v6 rIL_v6 1080 40 146 6306857 741668637 = (6307071, 741713655) := by decide +kernel
private theorem hPK_v6_5 : pluckerChunk 216 65 65 26 281 91 32 cML_v6 rIL_v6 1080 40 106 6307071 741713655 = (6307071, 741713655) := by decide +kernel
private theorem hPK_v6_6 : pluckerChunk 216 65 65 26 281 91 32 cML_v6 rIL_v6 1080 40 66 6307071 741713655 = (6307071, 741713655) := by decide +kernel
private theorem hPK_v6_7 : pluckerChunk 216 65 65 26 281 91 32 cML_v6 rIL_v6 1080 40 26 6307071 741713655 = (6307071, 741713655) := by decide +kernel
private theorem hPK_v6_8 : pluckerChunk 216 65 65 26 281 91 32 cML_v6 rIL_v6 1080 26 0 6307071 741713655 = (6307071, 741713655) := by decide +kernel
private theorem hPK_v6 : pluckerUGFast 216 65 65 26 281 91 = (6307071, 741713655) := by
  apply pluckerUGFast_of_chunk hMF_v6 hsB_v6 hML_v6 hRL_v6
  rw [show 65 + 281 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_0]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_1]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_2]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_3]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_4]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_5]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_6]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_7]
  exact hPK_v6_8

theorem entry6_2901 : proved 2901 3322 sheet6 := by
  change skewCheck 2901 3322 499 4 ⟨158, 216, 65, 65, 26, 91, 610⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)


theorem entry6_3001 : proved 3001 3322 sheet6 := by
  change skewCheck 3001 3322 499 4 ⟨158, 216, 65, 65, 26, 91, 610⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

def sheet22 : Device := ⟨⟨117, 160, 46, 46, 19, 32, 237⟩, 8500000, 15⟩

private def cML_z22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 389, 407, 424, 440, 455, 469, 482, 494, 505, 515, 524, 532, 539, 545, 550, 554, 557, 559]
private def rIL_z22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540]
private theorem hMF_z22 : cFastB 46 46 19 206 46 46 = 560 := by decide +kernel
private theorem hsB_z22 : Nat.sqrt 560 = 23 := by decide +kernel
private theorem hML_z22 : buildCMid 46 46 19 206 (nmin (160 + 1) 46) 0 = cML_z22 := by decide +kernel
private theorem hRL_z22 : buildRInf 15 560 200 1 = rIL_z22 := by decide +kernel
private theorem hPK_z22_0 : pluckerChunk 160 46 46 19 206 15 23 cML_z22 rIL_z22 560 40 212 0 0 = (758401, 14428454) := by decide +kernel
private theorem hPK_z22_1 : pluckerChunk 160 46 46 19 206 15 23 cML_z22 rIL_z22 560 40 172 758401 14428454 = (3027401, 91793636) := by decide +kernel
private theorem hPK_z22_2 : pluckerChunk 160 46 46 19 206 15 23 cML_z22 rIL_z22 560 40 132 3027401 91793636 = (4457601, 195399236) := by decide +kernel
private theorem hPK_z22_3 : pluckerChunk 160 46 46 19 206 15 23 cML_z22 rIL_z22 560 40 92 4457601 195399236 = (4994965, 254328694) := by decide +kernel
private theorem hPK_z22_4 : pluckerChunk 160 46 46 19 206 15 23 cML_z22 rIL_z22 560 40 52 4994965 254328694 = (5009931, 256455718) := by decide +kernel
private theorem hPK_z22_5 : pluckerChunk 160 46 46 19 206 15 23 cML_z22 rIL_z22 560 40 12 5009931 256455718 = (5009931, 256455718) := by decide +kernel
private theorem hPK_z22_6 : pluckerChunk 160 46 46 19 206 15 23 cML_z22 rIL_z22 560 12 0 5009931 256455718 = (5009931, 256455718) := by decide +kernel
private theorem hPK_z22 : pluckerUGFast 160 46 46 19 206 15 = (5009931, 256455718) := by
  apply pluckerUGFast_of_chunk hMF_z22 hsB_z22 hML_z22 hRL_z22
  rw [show 46 + 206 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_z22_0]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_z22_1]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_z22_2]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_z22_3]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z22_4]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z22_5]
  exact hPK_z22_6
private def cML_v22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 389, 407, 424, 440, 455, 469, 482, 494, 505, 515, 524, 532, 539, 545, 550, 554, 557, 559]
private def rIL_v22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem hMF_v22 : cFastB 46 46 19 206 46 46 = 560 := by decide +kernel
private theorem hsB_v22 : Nat.sqrt 560 = 23 := by decide +kernel
private theorem hML_v22 : buildCMid 46 46 19 206 (nmin (160 + 1) 46) 0 = cML_v22 := by decide +kernel
private theorem hRL_v22 : buildRInf 32 560 200 1 = rIL_v22 := by decide +kernel
private theorem hTS_v22 : triStatsFast 160 46 46 19 = (77280, 7043540, 2272900) := by decide +kernel
private theorem hTR_v22_0 : triRankChunk 117 46 46 19 80 81 0 = 506985 := by decide +kernel
private theorem hTR_v22_1 : triRankChunk 117 46 46 19 80 1 506985 = 2662119 := by decide +kernel
private theorem hTR_v22_2 : triRankChunk 117 46 46 19 1 0 2662119 = 2662236 := by decide +kernel
private theorem hTR_v22 : triRankFastB 117 160 46 46 19 = 2662236 := by
  apply triRankFastB_of_chunk
  rw [show 160 + 1 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_v22_0]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_v22_1]
  exact hTR_v22_2
private theorem hPK_v22_0 : pluckerChunk 160 46 46 19 206 32 23 cML_v22 rIL_v22 560 40 212 0 0 = (657251, 23682608) := by decide +kernel
private theorem hPK_v22_1 : pluckerChunk 160 46 46 19 206 32 23 cML_v22 rIL_v22 560 40 172 657251 23682608 = (2541896, 120533875) := by decide +kernel
private theorem hPK_v22_2 : pluckerChunk 160 46 46 19 206 32 23 cML_v22 rIL_v22 560 40 132 2541896 120533875 = (3577056, 213198195) := by decide +kernel
private theorem hPK_v22_3 : pluckerChunk 160 46 46 19 206 32 23 cML_v22 rIL_v22 560 40 92 3577056 213198195 = (3781036, 238372916) := by decide +kernel
private theorem hPK_v22_4 : pluckerChunk 160 46 46 19 206 32 23 cML_v22 rIL_v22 560 40 52 3781036 238372916 = (3781036, 238372916) := by decide +kernel
private theorem hPK_v22_5 : pluckerChunk 160 46 46 19 206 32 23 cML_v22 rIL_v22 560 40 12 3781036 238372916 = (3781036, 238372916) := by decide +kernel
private theorem hPK_v22_6 : pluckerChunk 160 46 46 19 206 32 23 cML_v22 rIL_v22 560 12 0 3781036 238372916 = (3781036, 238372916) := by decide +kernel
private theorem hPK_v22 : pluckerUGFast 160 46 46 19 206 32 = (3781036, 238372916) := by
  apply pluckerUGFast_of_chunk hMF_v22 hsB_v22 hML_v22 hRL_v22
  rw [show 46 + 206 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_v22_0]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_v22_1]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_v22_2]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_v22_3]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v22_4]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v22_5]
  exact hPK_v22_6

theorem entry22_2901 : proved 2901 3322 sheet22 := by
  change skewCheck 2901 3322 8500000 15 ⟨117, 160, 46, 46, 19, 32, 237⟩ = true
  exact skewCheck_of_vals hTS_v22 hTR_v22 hPK_z22 hPK_v22 (by decide +kernel)

def sheet38 : Device := ⟨⟨89, 122, 36, 36, 15, 36, 332⟩, 374, 2⟩

private def cML_z38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_z38 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333]
private theorem hMF_z38 : cFastB 36 36 15 158 36 36 = 352 := by decide +kernel
private theorem hsB_z38 : Nat.sqrt 352 = 18 := by decide +kernel
private theorem hML_z38 : buildCMid 36 36 15 158 (nmin (122 + 1) 36) 0 = cML_z38 := by decide +kernel
private theorem hRL_z38 : buildRInf 2 352 200 1 = rIL_z38 := by decide +kernel
private theorem hPK_z38_0 : pluckerChunk 122 36 36 15 158 2 18 cML_z38 rIL_z38 352 40 154 0 0 = (593429, 3676198) := by decide +kernel
private theorem hPK_z38_1 : pluckerChunk 122 36 36 15 158 2 18 cML_z38 rIL_z38 352 40 114 593429 3676198 = (1720521, 30238465) := by decide +kernel
private theorem hPK_z38_2 : pluckerChunk 122 36 36 15 158 2 18 cML_z38 rIL_z38 352 40 74 1720521 30238465 = (2296161, 65206985) := by decide +kernel
private theorem hPK_z38_3 : pluckerChunk 122 36 36 15 158 2 18 cML_z38 rIL_z38 352 40 34 2296161 65206985 = (2385240, 73458410) := by decide +kernel
private theorem hPK_z38_4 : pluckerChunk 122 36 36 15 158 2 18 cML_z38 rIL_z38 352 34 0 2385240 73458410 = (2385240, 73458410) := by decide +kernel
private theorem hPK_z38 : pluckerUGFast 122 36 36 15 158 2 = (2385240, 73458410) := by
  apply pluckerUGFast_of_chunk hMF_z38 hsB_z38 hML_z38 hRL_z38
  rw [show 36 + 158 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_z38_0]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_z38_1]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_z38_2]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_z38_3]
  exact hPK_z38_4
private def cML_v38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_v38 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331]
private theorem hMF_v38 : cFastB 36 36 15 158 36 36 = 352 := by decide +kernel
private theorem hsB_v38 : Nat.sqrt 352 = 18 := by decide +kernel
private theorem hML_v38 : buildCMid 36 36 15 158 (nmin (122 + 1) 36) 0 = cML_v38 := by decide +kernel
private theorem hRL_v38 : buildRInf 36 352 200 1 = rIL_v38 := by decide +kernel
private theorem hTS_v38 : triStatsFast 122 36 36 15 = (36960, 2576376, 849432) := by decide +kernel
private theorem hTR_v38_0 : triRankChunk 89 36 36 15 80 43 0 = 433324 := by decide +kernel
private theorem hTR_v38_1 : triRankChunk 89 36 36 15 43 0 433324 = 963348 := by decide +kernel
private theorem hTR_v38 : triRankFastB 89 122 36 36 15 = 963348 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 80 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_v38_0]
  exact hTR_v38_1
private theorem hPK_v38_0 : pluckerChunk 122 36 36 15 158 36 18 cML_v38 rIL_v38 352 40 154 0 0 = (395518, 15985858) := by decide +kernel
private theorem hPK_v38_1 : pluckerChunk 122 36 36 15 158 36 18 cML_v38 rIL_v38 352 40 114 395518 15985858 = (964878, 51116778) := by decide +kernel
private theorem hPK_v38_2 : pluckerChunk 122 36 36 15 158 36 18 cML_v38 rIL_v38 352 40 74 964878 51116778 = (1042967, 58432302) := by decide +kernel
private theorem hPK_v38_3 : pluckerChunk 122 36 36 15 158 36 18 cML_v38 rIL_v38 352 40 34 1042967 58432302 = (1042967, 58432302) := by decide +kernel
private theorem hPK_v38_4 : pluckerChunk 122 36 36 15 158 36 18 cML_v38 rIL_v38 352 34 0 1042967 58432302 = (1042967, 58432302) := by decide +kernel
private theorem hPK_v38 : pluckerUGFast 122 36 36 15 158 36 = (1042967, 58432302) := by
  apply pluckerUGFast_of_chunk hMF_v38 hsB_v38 hML_v38 hRL_v38
  rw [show 36 + 158 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_v38_0]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_v38_1]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_v38_2]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_v38_3]
  exact hPK_v38_4

theorem entry38_2601 : proved 2601 2900 sheet38 := by
  change skewCheck 2601 2900 374 2 ⟨89, 122, 36, 36, 15, 36, 332⟩ = true
  exact skewCheck_of_vals hTS_v38 hTR_v38 hPK_z38 hPK_v38 (by decide +kernel)

def sheet54 : Device := ⟨⟨76, 103, 34, 34, 15, 17, 109⟩, 119, 0⟩

private def cML_z54 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_z54 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306]
private theorem hMF_z54 : cFastB 34 34 15 137 34 34 = 320 := by decide +kernel
private theorem hsB_z54 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem hML_z54 : buildCMid 34 34 15 137 (nmin (103 + 1) 34) 0 = cML_z54 := by decide +kernel
private theorem hRL_z54 : buildRInf 0 320 200 1 = rIL_z54 := by decide +kernel
private theorem hPK_z54_0 : pluckerChunk 103 34 34 15 137 0 17 cML_z54 rIL_z54 320 40 131 0 0 = (484481, 2055002) := by decide +kernel
private theorem hPK_z54_1 : pluckerChunk 103 34 34 15 137 0 17 cML_z54 rIL_z54 320 40 91 484481 2055002 = (1313515, 19105421) := by decide +kernel
private theorem hPK_z54_2 : pluckerChunk 103 34 34 15 137 0 17 cML_z54 rIL_z54 320 40 51 1313515 19105421 = (1646755, 37705834) := by decide +kernel
private theorem hPK_z54_3 : pluckerChunk 103 34 34 15 137 0 17 cML_z54 rIL_z54 320 40 11 1646755 37705834 = (1661425, 38958901) := by decide +kernel
private theorem hPK_z54_4 : pluckerChunk 103 34 34 15 137 0 17 cML_z54 rIL_z54 320 11 0 1661425 38958901 = (1661425, 38958901) := by decide +kernel
private theorem hPK_z54 : pluckerUGFast 103 34 34 15 137 0 = (1661425, 38958901) := by
  apply pluckerUGFast_of_chunk hMF_z54 hsB_z54 hML_z54 hRL_z54
  rw [show 34 + 137 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_z54_0]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_z54_1]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z54_2]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z54_3]
  exact hPK_z54_4
private def cML_v54 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_v54 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297]
private theorem hMF_v54 : cFastB 34 34 15 137 34 34 = 320 := by decide +kernel
private theorem hsB_v54 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem hML_v54 : buildCMid 34 34 15 137 (nmin (103 + 1) 34) 0 = cML_v54 := by decide +kernel
private theorem hRL_v54 : buildRInf 17 320 200 1 = rIL_v54 := by decide +kernel
private theorem hTS_v54 : triStatsFast 103 34 34 15 = (27840, 1661680, 605480) := by decide +kernel
private theorem hTR_v54_0 : triRankChunk 76 34 34 15 80 24 0 = 472989 := by decide +kernel
private theorem hTR_v54_1 : triRankChunk 76 34 34 15 24 0 472989 = 618094 := by decide +kernel
private theorem hTR_v54 : triRankFastB 76 103 34 34 15 = 618094 := by
  apply triRankFastB_of_chunk
  rw [show 103 + 1 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_v54_0]
  exact hTR_v54_1
private theorem hPK_v54_0 : pluckerChunk 103 34 34 15 137 17 17 cML_v54 rIL_v54 320 40 131 0 0 = (385483, 8383196) := by decide +kernel
private theorem hPK_v54_1 : pluckerChunk 103 34 34 15 137 17 17 cML_v54 rIL_v54 320 40 91 385483 8383196 = (894643, 30914796) := by decide +kernel
private theorem hPK_v54_2 : pluckerChunk 103 34 34 15 137 17 17 cML_v54 rIL_v54 320 40 51 894643 30914796 = (961036, 35955548) := by decide +kernel
private theorem hPK_v54_3 : pluckerChunk 103 34 34 15 137 17 17 cML_v54 rIL_v54 320 40 11 961036 35955548 = (961036, 35955548) := by decide +kernel
private theorem hPK_v54_4 : pluckerChunk 103 34 34 15 137 17 17 cML_v54 rIL_v54 320 11 0 961036 35955548 = (961036, 35955548) := by decide +kernel
private theorem hPK_v54 : pluckerUGFast 103 34 34 15 137 17 = (961036, 35955548) := by
  apply pluckerUGFast_of_chunk hMF_v54 hsB_v54 hML_v54 hRL_v54
  rw [show 34 + 137 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_v54_0]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_v54_1]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v54_2]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v54_3]
  exact hPK_v54_4

theorem entry54_3201 : proved 3201 3322 sheet54 := by
  change skewCheck 3201 3322 119 0 ⟨76, 103, 34, 34, 15, 17, 109⟩ = true
  exact skewCheck_of_vals hTS_v54 hTR_v54 hPK_z54 hPK_v54 (by decide +kernel)

def sheet70 : Device := ⟨⟨57, 78, 25, 25, 11, 2, 86⟩, 85, 0⟩

private def cML_z70 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_z70 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169]
private theorem hMF_z70 : cFastB 25 25 11 103 25 25 = 180 := by decide +kernel
private theorem hsB_z70 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem hML_z70 : buildCMid 25 25 11 103 (nmin (78 + 1) 25) 0 = cML_z70 := by decide +kernel
private theorem hRL_z70 : buildRInf 0 180 200 1 = rIL_z70 := by decide +kernel
private theorem hPK_z70_0 : pluckerChunk 78 25 25 11 103 0 13 cML_z70 rIL_z70 180 40 88 0 0 = (264237, 1432753) := by decide +kernel
private theorem hPK_z70_1 : pluckerChunk 78 25 25 11 103 0 13 cML_z70 rIL_z70 180 40 48 264237 1432753 = (515263, 8392999) := by decide +kernel
private theorem hPK_z70_2 : pluckerChunk 78 25 25 11 103 0 13 cML_z70 rIL_z70 180 40 8 515263 8392999 = (538825, 9748424) := by decide +kernel
private theorem hPK_z70_3 : pluckerChunk 78 25 25 11 103 0 13 cML_z70 rIL_z70 180 8 0 538825 9748424 = (538825, 9748424) := by decide +kernel
private theorem hPK_z70 : pluckerUGFast 78 25 25 11 103 0 = (538825, 9748424) := by
  apply pluckerUGFast_of_chunk hMF_z70 hsB_z70 hML_z70 hRL_z70
  rw [show 25 + 103 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_z70_0]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_z70_1]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_z70_2]
  exact hPK_z70_3
private def cML_v70 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_v70 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem hMF_v70 : cFastB 25 25 11 103 25 25 = 180 := by decide +kernel
private theorem hsB_v70 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem hML_v70 : buildCMid 25 25 11 103 (nmin (78 + 1) 25) 0 = cML_v70 := by decide +kernel
private theorem hRL_v70 : buildRInf 2 180 200 1 = rIL_v70 := by decide +kernel
private theorem hTS_v70 : triStatsFast 78 25 25 11 = (11970, 538890, 190936) := by decide +kernel
private theorem hTR_v70_0 : triRankChunk 57 25 25 11 79 0 0 = 198554 := by decide +kernel
private theorem hTR_v70 : triRankFastB 57 78 25 25 11 = 198554 := by
  apply triRankFastB_of_chunk
  exact hTR_v70_0
private theorem hPK_v70_0 : pluckerChunk 78 25 25 11 103 2 13 cML_v70 rIL_v70 180 40 88 0 0 = (252551, 2034310) := by decide +kernel
private theorem hPK_v70_1 : pluckerChunk 78 25 25 11 103 2 13 cML_v70 rIL_v70 180 40 48 252551 2034310 = (468976, 8953489) := by decide +kernel
private theorem hPK_v70_2 : pluckerChunk 78 25 25 11 103 2 13 cML_v70 rIL_v70 180 40 8 468976 8953489 = (481054, 9692994) := by decide +kernel
private theorem hPK_v70_3 : pluckerChunk 78 25 25 11 103 2 13 cML_v70 rIL_v70 180 8 0 481054 9692994 = (481054, 9692994) := by decide +kernel
private theorem hPK_v70 : pluckerUGFast 78 25 25 11 103 2 = (481054, 9692994) := by
  apply pluckerUGFast_of_chunk hMF_v70 hsB_v70 hML_v70 hRL_v70
  rw [show 25 + 103 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_v70_0]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_v70_1]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_v70_2]
  exact hPK_v70_3

theorem entry70_2031 : proved 2031 2600 sheet70 := by
  change skewCheck 2031 2600 85 0 ⟨57, 78, 25, 25, 11, 2, 86⟩ = true
  exact skewCheck_of_vals hTS_v70 hTR_v70 hPK_z70 hPK_v70 (by decide +kernel)

def sheet86 : Device := ⟨⟨49, 67, 20, 20, 8, 1, 101⟩, 97, 0⟩

private def cML_z86 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_z86 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem hMF_z86 : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem hsB_z86 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem hML_z86 : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_z86 := by decide +kernel
private theorem hRL_z86 : buildRInf 0 117 200 1 = rIL_z86 := by decide +kernel
private theorem hPK_z86_0 : pluckerChunk 67 20 20 8 87 0 10 cML_z86 rIL_z86 117 40 67 0 0 = (162668, 1111062) := by decide +kernel
private theorem hPK_z86_1 : pluckerChunk 67 20 20 8 87 0 10 cML_z86 rIL_z86 117 40 27 162668 1111062 = (259152, 4112562) := by decide +kernel
private theorem hPK_z86_2 : pluckerChunk 67 20 20 8 87 0 10 cML_z86 rIL_z86 117 27 0 259152 4112562 = (259884, 4156234) := by decide +kernel
private theorem hPK_z86 : pluckerUGFast 67 20 20 8 87 0 = (259884, 4156234) := by
  apply pluckerUGFast_of_chunk hMF_z86 hsB_z86 hML_z86 hRL_z86
  rw [show 20 + 87 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_z86_0]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_z86_1]
  exact hPK_z86_2
private def cML_v86 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_v86 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_v86 : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem hsB_v86 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem hML_v86 : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_v86 := by decide +kernel
private theorem hRL_v86 : buildRInf 1 117 200 1 = rIL_v86 := by decide +kernel
private theorem hTS_v86 : triStatsFast 67 20 20 8 = (6786, 260052, 85626) := by decide +kernel
private theorem hTR_v86_0 : triRankChunk 49 20 20 8 68 0 0 = 98324 := by decide +kernel
private theorem hTR_v86 : triRankFastB 49 67 20 20 8 = 98324 := by
  apply triRankFastB_of_chunk
  exact hTR_v86_0
private theorem hPK_v86_0 : pluckerChunk 67 20 20 8 87 1 10 cML_v86 rIL_v86 117 40 67 0 0 = (157349, 1317414) := by decide +kernel
private theorem hPK_v86_1 : pluckerChunk 67 20 20 8 87 1 10 cML_v86 rIL_v86 117 40 27 157349 1317414 = (242689, 4130997) := by decide +kernel
private theorem hPK_v86_2 : pluckerChunk 67 20 20 8 87 1 10 cML_v86 rIL_v86 117 27 0 242689 4130997 = (242888, 4143363) := by decide +kernel
private theorem hPK_v86 : pluckerUGFast 67 20 20 8 87 1 = (242888, 4143363) := by
  apply pluckerUGFast_of_chunk hMF_v86 hsB_v86 hML_v86 hRL_v86
  rw [show 20 + 87 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_v86_0]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_v86_1]
  exact hPK_v86_2

theorem entry86_2031 : proved 2031 2600 sheet86 := by
  change skewCheck 2031 2600 97 0 ⟨49, 67, 20, 20, 8, 1, 101⟩ = true
  exact skewCheck_of_vals hTS_v86 hTR_v86 hPK_z86 hPK_v86 (by decide +kernel)

def sheet102 : Device := ⟨⟨43, 59, 17, 17, 6, 1, 101⟩, 25000, 5⟩

private def cML_z102 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_z102 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem hMF_z102 : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem hsB_z102 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_z102 : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_z102 := by decide +kernel
private theorem hRL_z102 : buildRInf 5 84 200 1 = rIL_z102 := by decide +kernel
private theorem hPK_z102_0 : pluckerChunk 59 17 17 6 76 5 9 cML_z102 rIL_z102 84 40 53 0 0 = (87792, 1281148) := by decide +kernel
private theorem hPK_z102_1 : pluckerChunk 59 17 17 6 76 5 9 cML_z102 rIL_z102 84 40 13 87792 1281148 = (107322, 2020042) := by decide +kernel
private theorem hPK_z102_2 : pluckerChunk 59 17 17 6 76 5 9 cML_z102 rIL_z102 84 13 0 107322 2020042 = (107322, 2020042) := by decide +kernel
private theorem hPK_z102 : pluckerUGFast 59 17 17 6 76 5 = (107322, 2020042) := by
  apply pluckerUGFast_of_chunk hMF_z102 hsB_z102 hML_z102 hRL_z102
  rw [show 17 + 76 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_z102_0]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_z102_1]
  exact hPK_z102_2
private def cML_v102 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_v102 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem hMF_v102 : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem hsB_v102 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_v102 : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_v102 := by decide +kernel
private theorem hRL_v102 : buildRInf 1 84 200 1 = rIL_v102 := by decide +kernel
private theorem hTS_v102 : triStatsFast 59 17 17 6 = (4326, 145334, 45528) := by decide +kernel
private theorem hTR_v102_0 : triRankChunk 43 17 17 6 60 0 0 = 55258 := by decide +kernel
private theorem hTR_v102 : triRankFastB 43 59 17 17 6 = 55258 := by
  apply triRankFastB_of_chunk
  exact hTR_v102_0
private theorem hPK_v102_0 : pluckerChunk 59 17 17 6 76 1 9 cML_v102 rIL_v102 84 40 53 0 0 = (101353, 967763) := by decide +kernel
private theorem hPK_v102_1 : pluckerChunk 59 17 17 6 76 1 9 cML_v102 rIL_v102 84 40 13 101353 967763 = (134535, 2073276) := by decide +kernel
private theorem hPK_v102_2 : pluckerChunk 59 17 17 6 76 1 9 cML_v102 rIL_v102 84 13 0 134535 2073276 = (134535, 2073276) := by decide +kernel
private theorem hPK_v102 : pluckerUGFast 59 17 17 6 76 1 = (134535, 2073276) := by
  apply pluckerUGFast_of_chunk hMF_v102 hsB_v102 hML_v102 hRL_v102
  rw [show 17 + 76 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_v102_0]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_v102_1]
  exact hPK_v102_2

theorem entry102_3001 : proved 3001 3322 sheet102 := by
  change skewCheck 3001 3322 25000 5 ⟨43, 59, 17, 17, 6, 1, 101⟩ = true
  exact skewCheck_of_vals hTS_v102 hTR_v102 hPK_z102 hPK_v102 (by decide +kernel)

def sheet118 : Device := ⟨⟨31, 42, 12, 12, 4, 1, 187⟩, 177, 0⟩

private def cML_z118 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_z118 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_z118 : cFastB 12 12 4 54 12 12 = 45 := by decide +kernel
private theorem hsB_z118 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_z118 : buildCMid 12 12 4 54 (nmin (42 + 1) 12) 0 = cML_z118 := by decide +kernel
private theorem hRL_z118 : buildRInf 0 45 200 1 = rIL_z118 := by decide +kernel
private theorem hPK_z118_0 : pluckerChunk 42 12 12 4 54 0 6 cML_z118 rIL_z118 45 40 26 0 0 = (37196, 338886) := by decide +kernel
private theorem hPK_z118_1 : pluckerChunk 42 12 12 4 54 0 6 cML_z118 rIL_z118 45 26 0 37196 338886 = (39660, 414787) := by decide +kernel
private theorem hPK_z118 : pluckerUGFast 42 12 12 4 54 0 = (39660, 414787) := by
  apply pluckerUGFast_of_chunk hMF_z118 hsB_z118 hML_z118 hRL_z118
  rw [show 12 + 54 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_z118_0]
  exact hPK_z118_1
private def cML_v118 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_v118 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39]
private theorem hMF_v118 : cFastB 12 12 4 54 12 12 = 45 := by decide +kernel
private theorem hsB_v118 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_v118 : buildCMid 12 12 4 54 (nmin (42 + 1) 12) 0 = cML_v118 := by decide +kernel
private theorem hRL_v118 : buildRInf 1 45 200 1 = rIL_v118 := by decide +kernel
private theorem hTS_v118 : triStatsFast 42 12 12 4 = (1665, 39765, 12190) := by decide +kernel
private theorem hTR_v118_0 : triRankChunk 31 12 12 4 43 0 0 = 15730 := by decide +kernel
private theorem hTR_v118 : triRankFastB 31 42 12 12 4 = 15730 := by
  apply triRankFastB_of_chunk
  exact hTR_v118_0
private theorem hPK_v118_0 : pluckerChunk 42 12 12 4 54 1 6 cML_v118 rIL_v118 45 40 26 0 0 = (34403, 362713) := by decide +kernel
private theorem hPK_v118_1 : pluckerChunk 42 12 12 4 54 1 6 cML_v118 rIL_v118 45 26 0 34403 362713 = (35918, 411976) := by decide +kernel
private theorem hPK_v118 : pluckerUGFast 42 12 12 4 54 1 = (35918, 411976) := by
  apply pluckerUGFast_of_chunk hMF_v118 hsB_v118 hML_v118 hRL_v118
  rw [show 12 + 54 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_v118_0]
  exact hPK_v118_1

theorem entry118_3001 : proved 3001 3322 sheet118 := by
  change skewCheck 3001 3322 177 0 ⟨31, 42, 12, 12, 4, 1, 187⟩ = true
  exact skewCheck_of_vals hTS_v118 hTR_v118 hPK_z118 hPK_v118 (by decide +kernel)


end Koala7039.Projection.Cases
