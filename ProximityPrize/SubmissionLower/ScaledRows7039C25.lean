import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet25 : Device := ⟨⟨97, 133, 39, 39, 15, 10, 142⟩, 8500000, 15⟩

private def cML_z25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 295, 309, 322, 334, 345, 355, 364, 372, 379, 385, 390, 394, 397, 399]
private def rIL_z25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396]
private theorem hMF_z25 : cFastB 39 39 15 172 39 39 = 400 := by decide +kernel
private theorem hsB_z25 : Nat.sqrt 400 = 20 := by decide +kernel
private theorem hML_z25 : buildCMid 39 39 15 172 (nmin (133 + 1) 39) 0 = cML_z25 := by decide +kernel
private theorem hRL_z25 : buildRInf 15 400 200 1 = rIL_z25 := by decide +kernel
private theorem hPK_z25_0 : pluckerChunk 133 39 39 15 172 15 20 cML_z25 rIL_z25 400 40 171 0 0 = (590411, 11299649) := by decide +kernel
private theorem hPK_z25_1 : pluckerChunk 133 39 39 15 172 15 20 cML_z25 rIL_z25 400 40 131 590411 11299649 = (1767977, 57662320) := by decide +kernel
private theorem hPK_z25_2 : pluckerChunk 133 39 39 15 172 15 20 cML_z25 rIL_z25 400 40 91 1767977 57662320 = (2305658, 99350775) := by decide +kernel
private theorem hPK_z25_3 : pluckerChunk 133 39 39 15 172 15 20 cML_z25 rIL_z25 400 40 51 2305658 99350775 = (2349107, 104088973) := by decide +kernel
private theorem hPK_z25_4 : pluckerChunk 133 39 39 15 172 15 20 cML_z25 rIL_z25 400 40 11 2349107 104088973 = (2349107, 104088973) := by decide +kernel
private theorem hPK_z25_5 : pluckerChunk 133 39 39 15 172 15 20 cML_z25 rIL_z25 400 11 0 2349107 104088973 = (2349107, 104088973) := by decide +kernel
private theorem hPK_z25 : pluckerUGFast 133 39 39 15 172 15 = (2349107, 104088973) := by
  apply pluckerUGFast_of_chunk hMF_z25 hsB_z25 hML_z25 hRL_z25
  rw [show 39 + 172 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_z25_0]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_z25_1]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_z25_2]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z25_3]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z25_4]
  exact hPK_z25_5
private def cML_v25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 295, 309, 322, 334, 345, 355, 364, 372, 379, 385, 390, 394, 397, 399]
private def rIL_v25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387]
private theorem hMF_v25 : cFastB 39 39 15 172 39 39 = 400 := by decide +kernel
private theorem hsB_v25 : Nat.sqrt 400 = 20 := by decide +kernel
private theorem hML_v25 : buildCMid 39 39 15 172 (nmin (133 + 1) 39) 0 = cML_v25 := by decide +kernel
private theorem hRL_v25 : buildRInf 10 400 200 1 = rIL_v25 := by decide +kernel
private theorem hTS_v25 : triStatsFast 133 39 39 15 = (45800, 3477600, 1129440) := by decide +kernel
private theorem hTR_v25_0 : triRankChunk 97 39 39 15 80 54 0 = 448556 := by decide +kernel
private theorem hTR_v25_1 : triRankChunk 97 39 39 15 54 0 448556 = 1301556 := by decide +kernel
private theorem hTR_v25 : triRankFastB 97 133 39 39 15 = 1301556 := by
  apply triRankFastB_of_chunk
  rw [show 133 + 1 = 80 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_v25_0]
  exact hTR_v25_1
private theorem hPK_v25_0 : pluckerChunk 133 39 39 15 172 10 20 cML_v25 rIL_v25 400 40 171 0 0 = (619811, 8761339) := by decide +kernel
private theorem hPK_v25_1 : pluckerChunk 133 39 39 15 172 10 20 cML_v25 rIL_v25 400 40 131 619811 8761339 = (1891146, 51492847) := by decide +kernel
private theorem hPK_v25_2 : pluckerChunk 133 39 39 15 172 10 20 cML_v25 rIL_v25 400 40 91 1891146 51492847 = (2524186, 97044647) := by decide +kernel
private theorem hPK_v25_3 : pluckerChunk 133 39 39 15 172 10 20 cML_v25 rIL_v25 400 40 51 2524186 97044647 = (2609121, 105885589) := by decide +kernel
private theorem hPK_v25_4 : pluckerChunk 133 39 39 15 172 10 20 cML_v25 rIL_v25 400 40 11 2609121 105885589 = (2609121, 105885589) := by decide +kernel
private theorem hPK_v25_5 : pluckerChunk 133 39 39 15 172 10 20 cML_v25 rIL_v25 400 11 0 2609121 105885589 = (2609121, 105885589) := by decide +kernel
private theorem hPK_v25 : pluckerUGFast 133 39 39 15 172 10 = (2609121, 105885589) := by
  apply pluckerUGFast_of_chunk hMF_v25 hsB_v25 hML_v25 hRL_v25
  rw [show 39 + 172 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_v25_0]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_v25_1]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_v25_2]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v25_3]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v25_4]
  exact hPK_v25_5

theorem entry25_2341 : proved 2341 2600 sheet25 := by
  change skewCheck 2341 2600 8500000 15 ⟨97, 133, 39, 39, 15, 10, 142⟩ = true
  exact skewCheck_of_vals hTS_v25 hTR_v25 hPK_z25 hPK_v25 (by decide +kernel)

def sheet53 : Device := ⟨⟨76, 104, 31, 31, 12, 21, 226⟩, 279, 1⟩

private def cML_z53 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_z53 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem hMF_z53 : cFastB 31 31 12 135 31 31 = 260 := by decide +kernel
private theorem hsB_z53 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem hML_z53 : buildCMid 31 31 12 135 (nmin (104 + 1) 31) 0 = cML_z53 := by decide +kernel
private theorem hRL_z53 : buildRInf 1 260 200 1 = rIL_z53 := by decide +kernel
private theorem hPK_z53_0 : pluckerChunk 104 31 31 12 135 1 16 cML_z53 rIL_z53 260 40 126 0 0 = (445781, 2548696) := by decide +kernel
private theorem hPK_z53_1 : pluckerChunk 104 31 31 12 135 1 16 cML_z53 rIL_z53 260 40 86 445781 2548696 = (1085806, 19138917) := by decide +kernel
private theorem hPK_z53_2 : pluckerChunk 104 31 31 12 135 1 16 cML_z53 rIL_z53 260 40 46 1085806 19138917 = (1316006, 33334686) := by decide +kernel
private theorem hPK_z53_3 : pluckerChunk 104 31 31 12 135 1 16 cML_z53 rIL_z53 260 40 6 1316006 33334686 = (1320708, 33763587) := by decide +kernel
private theorem hPK_z53_4 : pluckerChunk 104 31 31 12 135 1 16 cML_z53 rIL_z53 260 6 0 1320708 33763587 = (1320708, 33763587) := by decide +kernel
private theorem hPK_z53 : pluckerUGFast 104 31 31 12 135 1 = (1320708, 33763587) := by
  apply pluckerUGFast_of_chunk hMF_z53 hsB_z53 hML_z53 hRL_z53
  rw [show 31 + 135 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_z53_0]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_z53_1]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_z53_2]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_z53_3]
  exact hPK_z53_4
private def cML_v53 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_v53 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem hMF_v53 : cFastB 31 31 12 135 31 31 = 260 := by decide +kernel
private theorem hsB_v53 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem hML_v53 : buildCMid 31 31 12 135 (nmin (104 + 1) 31) 0 = cML_v53 := by decide +kernel
private theorem hRL_v53 : buildRInf 21 260 200 1 = rIL_v53 := by decide +kernel
private theorem hTS_v53 : triStatsFast 104 31 31 12 = (23270, 1384240, 455442) := by decide +kernel
private theorem hTR_v53_0 : triRankChunk 76 31 31 12 80 25 0 = 371454 := by decide +kernel
private theorem hTR_v53_1 : triRankChunk 76 31 31 12 25 0 371454 = 519320 := by decide +kernel
private theorem hTR_v53 : triRankFastB 76 104 31 31 12 = 519320 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_v53_0]
  exact hTR_v53_1
private theorem hPK_v53_0 : pluckerChunk 104 31 31 12 135 21 16 cML_v53 rIL_v53 260 40 126 0 0 = (337325, 8961350) := by decide +kernel
private theorem hPK_v53_1 : pluckerChunk 104 31 31 12 135 21 16 cML_v53 rIL_v53 260 40 86 337325 8961350 = (705565, 27637830) := by decide +kernel
private theorem hPK_v53_2 : pluckerChunk 104 31 31 12 135 21 16 cML_v53 rIL_v53 260 40 46 705565 27637830 = (738922, 30357246) := by decide +kernel
private theorem hPK_v53_3 : pluckerChunk 104 31 31 12 135 21 16 cML_v53 rIL_v53 260 40 6 738922 30357246 = (738922, 30357246) := by decide +kernel
private theorem hPK_v53_4 : pluckerChunk 104 31 31 12 135 21 16 cML_v53 rIL_v53 260 6 0 738922 30357246 = (738922, 30357246) := by decide +kernel
private theorem hPK_v53 : pluckerUGFast 104 31 31 12 135 21 = (738922, 30357246) := by
  apply pluckerUGFast_of_chunk hMF_v53 hsB_v53 hML_v53 hRL_v53
  rw [show 31 + 135 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_v53_0]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_v53_1]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_v53_2]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_v53_3]
  exact hPK_v53_4

theorem entry53_2341 : proved 2341 2600 sheet53 := by
  change skewCheck 2341 2600 279 1 ⟨76, 104, 31, 31, 12, 21, 226⟩ = true
  exact skewCheck_of_vals hTS_v53 hTR_v53 hPK_z53 hPK_v53 (by decide +kernel)

def sheet81 : Device := ⟨⟨69, 94, 28, 28, 10, 5, 113⟩, 8500000, 10⟩

private def cML_z81 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206, 208]
private def rIL_z81 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196]
private theorem hMF_z81 : cFastB 28 28 10 122 28 28 = 209 := by decide +kernel
private theorem hsB_z81 : Nat.sqrt 209 = 14 := by decide +kernel
private theorem hML_z81 : buildCMid 28 28 10 122 (nmin (94 + 1) 28) 0 = cML_z81 := by decide +kernel
private theorem hRL_z81 : buildRInf 10 209 200 1 = rIL_z81 := by decide +kernel
private theorem hPK_z81_0 : pluckerChunk 94 28 28 10 122 10 14 cML_z81 rIL_z81 209 40 110 0 0 = (304845, 5008567) := by decide +kernel
private theorem hPK_z81_1 : pluckerChunk 94 28 28 10 122 10 14 cML_z81 rIL_z81 209 40 70 304845 5008567 = (600385, 17478487) := by decide +kernel
private theorem hPK_z81_2 : pluckerChunk 94 28 28 10 122 10 14 cML_z81 rIL_z81 209 40 30 600385 17478487 = (626829, 19401732) := by decide +kernel
private theorem hPK_z81_3 : pluckerChunk 94 28 28 10 122 10 14 cML_z81 rIL_z81 209 30 0 626829 19401732 = (626829, 19401732) := by decide +kernel
private theorem hPK_z81 : pluckerUGFast 94 28 28 10 122 10 = (626829, 19401732) := by
  apply pluckerUGFast_of_chunk hMF_z81 hsB_z81 hML_z81 hRL_z81
  rw [show 28 + 122 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_z81_0]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_z81_1]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_z81_2]
  exact hPK_z81_3
private def cML_v81 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206, 208]
private def rIL_v81 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195]
private theorem hMF_v81 : cFastB 28 28 10 122 28 28 = 209 := by decide +kernel
private theorem hsB_v81 : Nat.sqrt 209 = 14 := by decide +kernel
private theorem hML_v81 : buildCMid 28 28 10 122 (nmin (94 + 1) 28) 0 = cML_v81 := by decide +kernel
private theorem hRL_v81 : buildRInf 5 209 200 1 = rIL_v81 := by decide +kernel
private theorem hTS_v81 : triStatsFast 94 28 28 10 = (16929, 909986, 295471) := by decide +kernel
private theorem hTR_v81_0 : triRankChunk 69 28 28 10 80 15 0 = 307061 := by decide +kernel
private theorem hTR_v81_1 : triRankChunk 69 28 28 10 15 0 307061 = 345726 := by decide +kernel
private theorem hTR_v81 : triRankFastB 69 94 28 28 10 = 345726 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_v81_0]
  exact hTR_v81_1
private theorem hPK_v81_0 : pluckerChunk 94 28 28 10 122 5 14 cML_v81 rIL_v81 209 40 110 0 0 = (330125, 3637310) := by decide +kernel
private theorem hPK_v81_1 : pluckerChunk 94 28 28 10 122 5 14 cML_v81 rIL_v81 209 40 70 330125 3637310 = (680140, 16270992) := by decide +kernel
private theorem hPK_v81_2 : pluckerChunk 94 28 28 10 122 5 14 cML_v81 rIL_v81 209 40 30 680140 16270992 = (732980, 19849651) := by decide +kernel
private theorem hPK_v81_3 : pluckerChunk 94 28 28 10 122 5 14 cML_v81 rIL_v81 209 30 0 732980 19849651 = (732980, 19849651) := by decide +kernel
private theorem hPK_v81 : pluckerUGFast 94 28 28 10 122 5 = (732980, 19849651) := by
  apply pluckerUGFast_of_chunk hMF_v81 hsB_v81 hML_v81 hRL_v81
  rw [show 28 + 122 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_v81_0]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_v81_1]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_v81_2]
  exact hPK_v81_3

theorem entry81_2901 : proved 2901 3200 sheet81 := by
  change skewCheck 2901 3200 8500000 10 ⟨69, 94, 28, 28, 10, 5, 113⟩ = true
  exact skewCheck_of_vals hTS_v81 hTR_v81 hPK_z81 hPK_v81 (by decide +kernel)

def sheet109 : Device := ⟨⟨59, 81, 23, 23, 8, 15, 219⟩, 279, 1⟩

private def cML_z109 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_z109 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem hMF_z109 : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem hsB_z109 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem hML_z109 : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_z109 := by decide +kernel
private theorem hRL_z109 : buildRInf 1 144 200 1 = rIL_z109 := by decide +kernel
private theorem hPK_z109_0 : pluckerChunk 81 23 23 8 104 1 12 cML_z109 rIL_z109 144 40 87 0 0 = (232377, 1765104) := by decide +kernel
private theorem hPK_z109_1 : pluckerChunk 81 23 23 8 104 1 12 cML_z109 rIL_z109 144 40 47 232377 1765104 = (425172, 8132116) := by decide +kernel
private theorem hPK_z109_2 : pluckerChunk 81 23 23 8 104 1 12 cML_z109 rIL_z109 144 40 7 425172 8132116 = (440330, 9081902) := by decide +kernel
private theorem hPK_z109_3 : pluckerChunk 81 23 23 8 104 1 12 cML_z109 rIL_z109 144 7 0 440330 9081902 = (440330, 9081902) := by decide +kernel
private theorem hPK_z109 : pluckerUGFast 81 23 23 8 104 1 = (440330, 9081902) := by
  apply pluckerUGFast_of_chunk hMF_z109 hsB_z109 hML_z109 hRL_z109
  rw [show 23 + 104 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_z109_0]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_z109_1]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_z109_2]
  exact hPK_z109_3
private def cML_v109 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_v109 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127]
private theorem hMF_v109 : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem hsB_v109 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem hML_v109 : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_v109 := by decide +kernel
private theorem hRL_v109 : buildRInf 15 144 200 1 = rIL_v109 := by decide +kernel
private theorem hTS_v109 : triStatsFast 81 23 23 8 = (10152, 467520, 144876) := by decide +kernel
private theorem hTR_v109_0 : triRankChunk 59 23 23 8 80 2 0 = 177067 := by decide +kernel
private theorem hTR_v109_1 : triRankChunk 59 23 23 8 2 0 177067 = 177300 := by decide +kernel
private theorem hTR_v109 : triRankFastB 59 81 23 23 8 = 177300 := by
  apply triRankFastB_of_chunk
  rw [show 81 + 1 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_v109_0]
  exact hTR_v109_1
private theorem hPK_v109_0 : pluckerChunk 81 23 23 8 104 15 12 cML_v109 rIL_v109 144 40 87 0 0 = (174472, 4021043) := by decide +kernel
private theorem hPK_v109_1 : pluckerChunk 81 23 23 8 104 15 12 cML_v109 rIL_v109 144 40 47 174472 4021043 = (264553, 8316519) := by decide +kernel
private theorem hPK_v109_2 : pluckerChunk 81 23 23 8 104 15 12 cML_v109 rIL_v109 144 40 7 264553 8316519 = (264553, 8316519) := by decide +kernel
private theorem hPK_v109_3 : pluckerChunk 81 23 23 8 104 15 12 cML_v109 rIL_v109 144 7 0 264553 8316519 = (264553, 8316519) := by decide +kernel
private theorem hPK_v109 : pluckerUGFast 81 23 23 8 104 15 = (264553, 8316519) := by
  apply pluckerUGFast_of_chunk hMF_v109 hsB_v109 hML_v109 hRL_v109
  rw [show 23 + 104 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_v109_0]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_v109_1]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_v109_2]
  exact hPK_v109_3

theorem entry109_3201 : proved 3201 3429 sheet109 := by
  change skewCheck 3201 3429 279 1 ⟨59, 81, 23, 23, 8, 15, 219⟩ = true
  exact skewCheck_of_vals hTS_v109 hTR_v109 hPK_z109 hPK_v109 (by decide +kernel)

def sheet137 : Device := ⟨⟨52, 71, 22, 22, 9, 5, 77⟩, 319, 0⟩

private def cML_z137 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_z137 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132]
private theorem hMF_z137 : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem hsB_z137 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_z137 : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_z137 := by decide +kernel
private theorem hRL_z137 : buildRInf 0 140 200 1 = rIL_z137 := by decide +kernel
private theorem hPK_z137_0 : pluckerChunk 71 22 22 9 93 0 11 cML_z137 rIL_z137 140 40 75 0 0 = (199267, 1237046) := by decide +kernel
private theorem hPK_z137_1 : pluckerChunk 71 22 22 9 93 0 11 cML_z137 rIL_z137 140 40 35 199267 1237046 = (343936, 5568901) := by decide +kernel
private theorem hPK_z137_2 : pluckerChunk 71 22 22 9 93 0 11 cML_z137 rIL_z137 140 35 0 343936 5568901 = (348248, 5821264) := by decide +kernel
private theorem hPK_z137 : pluckerUGFast 71 22 22 9 93 0 = (348248, 5821264) := by
  apply pluckerUGFast_of_chunk hMF_z137 hsB_z137 hML_z137 hRL_z137
  rw [show 22 + 93 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_z137_0]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_z137_1]
  exact hPK_z137_2
private def cML_v137 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_v137 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137]
private theorem hMF_v137 : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem hsB_v137 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_v137 : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_v137 := by decide +kernel
private theorem hRL_v137 : buildRInf 5 140 200 1 = rIL_v137 := by decide +kernel
private theorem hTS_v137 : triStatsFast 71 22 22 9 = (8540, 348425, 118875) := by decide +kernel
private theorem hTR_v137_0 : triRankChunk 52 22 22 9 72 0 0 = 130596 := by decide +kernel
private theorem hTR_v137 : triRankFastB 52 71 22 22 9 = 130596 := by
  apply triRankFastB_of_chunk
  exact hTR_v137_0
private theorem hPK_v137_0 : pluckerChunk 71 22 22 9 93 5 11 cML_v137 rIL_v137 140 40 75 0 0 = (174028, 2231932) := by decide +kernel
private theorem hPK_v137_1 : pluckerChunk 71 22 22 9 93 5 11 cML_v137 rIL_v137 140 40 35 174028 2231932 = (266059, 5680999) := by decide +kernel
private theorem hPK_v137_2 : pluckerChunk 71 22 22 9 93 5 11 cML_v137 rIL_v137 140 35 0 266059 5680999 = (266081, 5682514) := by decide +kernel
private theorem hPK_v137 : pluckerUGFast 71 22 22 9 93 5 = (266081, 5682514) := by
  apply pluckerUGFast_of_chunk hMF_v137 hsB_v137 hML_v137 hRL_v137
  rw [show 22 + 93 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_v137_0]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_v137_1]
  exact hPK_v137_2

theorem entry137_2341 : proved 2341 2600 sheet137 := by
  change skewCheck 2341 2600 319 0 ⟨52, 71, 22, 22, 9, 5, 77⟩ = true
  exact skewCheck_of_vals hTS_v137 hTR_v137 hPK_z137 hPK_v137 (by decide +kernel)

def sheet165 : Device := ⟨⟨42, 57, 17, 17, 7, 1, 65⟩, 319, 0⟩

private def cML_z165 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_z165 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem hMF_z165 : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem hsB_z165 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_z165 : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_z165 := by decide +kernel
private theorem hRL_z165 : buildRInf 0 88 200 1 = rIL_z165 := by decide +kernel
private theorem hPK_z165_0 : pluckerChunk 57 17 17 7 74 0 9 cML_z165 rIL_z165 88 40 51 0 0 = (105270, 817284) := by decide +kernel
private theorem hPK_z165_1 : pluckerChunk 57 17 17 7 74 0 9 cML_z165 rIL_z165 88 40 11 105270 817284 = (141940, 1945571) := by decide +kernel
private theorem hPK_z165_2 : pluckerChunk 57 17 17 7 74 0 9 cML_z165 rIL_z165 88 11 0 141940 1945571 = (141940, 1945571) := by decide +kernel
private theorem hPK_z165 : pluckerUGFast 57 17 17 7 74 0 = (141940, 1945571) := by
  apply pluckerUGFast_of_chunk hMF_z165 hsB_z165 hML_z165 hRL_z165
  rw [show 17 + 74 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z165_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z165_1]
  exact hPK_z165_2
private def cML_v165 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_v165 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_v165 : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem hsB_v165 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_v165 : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_v165 := by decide +kernel
private theorem hRL_v165 : buildRInf 1 88 200 1 = rIL_v165 := by decide +kernel
private theorem hTS_v165 : triStatsFast 57 17 17 7 = (4356, 141988, 46772) := by decide +kernel
private theorem hTR_v165_0 : triRankChunk 42 17 17 7 58 0 0 = 54795 := by decide +kernel
private theorem hTR_v165 : triRankFastB 42 57 17 17 7 = 54795 := by
  apply triRankFastB_of_chunk
  exact hTR_v165_0
private theorem hPK_v165_0 : pluckerChunk 57 17 17 7 74 1 9 cML_v165 rIL_v165 88 40 51 0 0 = (100644, 942206) := by decide +kernel
private theorem hPK_v165_1 : pluckerChunk 57 17 17 7 74 1 9 cML_v165 rIL_v165 88 40 11 100644 942206 = (131336, 1938424) := by decide +kernel
private theorem hPK_v165_2 : pluckerChunk 57 17 17 7 74 1 9 cML_v165 rIL_v165 88 11 0 131336 1938424 = (131336, 1938424) := by decide +kernel
private theorem hPK_v165 : pluckerUGFast 57 17 17 7 74 1 = (131336, 1938424) := by
  apply pluckerUGFast_of_chunk hMF_v165 hsB_v165 hML_v165 hRL_v165
  rw [show 17 + 74 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v165_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v165_1]
  exact hPK_v165_2

theorem entry165_2341 : proved 2341 2600 sheet165 := by
  change skewCheck 2341 2600 319 0 ⟨42, 57, 17, 17, 7, 1, 65⟩ = true
  exact skewCheck_of_vals hTS_v165 hTR_v165 hPK_z165 hPK_v165 (by decide +kernel)

def sheet193 : Device := ⟨⟨36, 49, 15, 15, 6, 2, 68⟩, 139, 0⟩

private def cML_z193 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_z193 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_z193 : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem hsB_z193 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_z193 : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_z193 := by decide +kernel
private theorem hRL_z193 : buildRInf 0 70 200 1 = rIL_z193 := by decide +kernel
private theorem hPK_z193_0 : pluckerChunk 49 15 15 6 64 0 8 cML_z193 rIL_z193 70 40 39 0 0 = (70158, 583307) := by decide +kernel
private theorem hPK_z193_1 : pluckerChunk 49 15 15 6 64 0 8 cML_z193 rIL_z193 70 39 0 70158 583307 = (83574, 986505) := by decide +kernel
private theorem hPK_z193 : pluckerUGFast 49 15 15 6 64 0 = (83574, 986505) := by
  apply pluckerUGFast_of_chunk hMF_z193 hsB_z193 hML_z193 hRL_z193
  rw [show 15 + 64 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z193_0]
  exact hPK_z193_1
private def cML_v193 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_v193 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63]
private theorem hMF_v193 : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem hsB_v193 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_v193 : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_v193 := by decide +kernel
private theorem hRL_v193 : buildRInf 2 70 200 1 = rIL_v193 := by decide +kernel
private theorem hTS_v193 : triStatsFast 49 15 15 6 = (2975, 83615, 28000) := by decide +kernel
private theorem hTR_v193_0 : triRankChunk 36 15 15 6 50 0 0 = 31933 := by decide +kernel
private theorem hTR_v193 : triRankFastB 36 49 15 15 6 = 31933 := by
  apply triRankFastB_of_chunk
  exact hTR_v193_0
private theorem hPK_v193_0 : pluckerChunk 49 15 15 6 64 2 8 cML_v193 rIL_v193 70 40 39 0 0 = (62746, 705682) := by decide +kernel
private theorem hPK_v193_1 : pluckerChunk 49 15 15 6 64 2 8 cML_v193 rIL_v193 70 39 0 62746 705682 = (70856, 974368) := by decide +kernel
private theorem hPK_v193 : pluckerUGFast 49 15 15 6 64 2 = (70856, 974368) := by
  apply pluckerUGFast_of_chunk hMF_v193 hsB_v193 hML_v193 hRL_v193
  rw [show 15 + 64 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v193_0]
  exact hPK_v193_1

theorem entry193_3201 : proved 3201 3429 sheet193 := by
  change skewCheck 3201 3429 139 0 ⟨36, 49, 15, 15, 6, 2, 68⟩ = true
  exact skewCheck_of_vals hTS_v193 hTR_v193 hPK_z193 hPK_v193 (by decide +kernel)

def sheet221 : Device := ⟨⟨30, 41, 11, 11, 4, 0, 151⟩, 139, 0⟩

private def cML_z221 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_z221 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem hMF_z221 : cFastB 11 11 4 52 11 11 = 40 := by decide +kernel
private theorem hsB_z221 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem hML_z221 : buildCMid 11 11 4 52 (nmin (41 + 1) 11) 0 = cML_z221 := by decide +kernel
private theorem hRL_z221 : buildRInf 0 40 200 1 = rIL_z221 := by decide +kernel
private theorem hPK_z221_0 : pluckerChunk 41 11 11 4 52 0 6 cML_z221 rIL_z221 40 40 23 0 0 = (32157, 299934) := by decide +kernel
private theorem hPK_z221_1 : pluckerChunk 41 11 11 4 52 0 6 cML_z221 rIL_z221 40 23 0 32157 299934 = (33765, 350227) := by decide +kernel
private theorem hPK_z221 : pluckerUGFast 41 11 11 4 52 0 = (33765, 350227) := by
  apply pluckerUGFast_of_chunk hMF_z221 hsB_z221 hML_z221 hRL_z221
  rw [show 11 + 52 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_z221_0]
  exact hPK_z221_1
private def cML_v221 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_v221 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem hMF_v221 : cFastB 11 11 4 52 11 11 = 40 := by decide +kernel
private theorem hsB_v221 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem hML_v221 : buildCMid 11 11 4 52 (nmin (41 + 1) 11) 0 = cML_v221 := by decide +kernel
private theorem hRL_v221 : buildRInf 0 40 200 1 = rIL_v221 := by decide +kernel
private theorem hTS_v221 : triStatsFast 41 11 11 4 = (1460, 33800, 9930) := by decide +kernel
private theorem hTR_v221_0 : triRankChunk 30 11 11 4 42 0 0 = 13330 := by decide +kernel
private theorem hTR_v221 : triRankFastB 30 41 11 11 4 = 13330 := by
  apply triRankFastB_of_chunk
  exact hTR_v221_0
private theorem hPK_v221_0 : pluckerChunk 41 11 11 4 52 0 6 cML_v221 rIL_v221 40 40 23 0 0 = (32157, 299934) := by decide +kernel
private theorem hPK_v221_1 : pluckerChunk 41 11 11 4 52 0 6 cML_v221 rIL_v221 40 23 0 32157 299934 = (33765, 350227) := by decide +kernel
private theorem hPK_v221 : pluckerUGFast 41 11 11 4 52 0 = (33765, 350227) := by
  apply pluckerUGFast_of_chunk hMF_v221 hsB_v221 hML_v221 hRL_v221
  rw [show 11 + 52 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_v221_0]
  exact hPK_v221_1

theorem entry221_2901 : proved 2901 3200 sheet221 := by
  change skewCheck 2901 3200 139 0 ⟨30, 41, 11, 11, 4, 0, 151⟩ = true
  exact skewCheck_of_vals hTS_v221 hTR_v221 hPK_z221 hPK_v221 (by decide +kernel)


end Koala7039.Projection.Cases
