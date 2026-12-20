import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet8 : Device := ⟨⟨153, 209, 65, 65, 27, 92, 335⟩, 699, 3⟩

private def cML_z8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 714, 741, 767, 792, 816, 839, 861, 882, 902, 921, 939, 956, 972, 987, 1001, 1014, 1026, 1037, 1047, 1056, 1064, 1071, 1077, 1082, 1086, 1089, 1091]
private def rIL_z8 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071]
private theorem hMF_z8 : cFastB 65 65 27 274 65 65 = 1092 := by decide +kernel
private theorem hsB_z8 : Nat.sqrt 1092 = 33 := by decide +kernel
private theorem hML_z8 : buildCMid 65 65 27 274 (nmin (209 + 1) 65) 0 = cML_z8 := by decide +kernel
private theorem hRL_z8 : buildRInf 3 1092 200 1 = rIL_z8 := by decide +kernel
private theorem hPK_z8_0 : pluckerChunk 209 65 65 27 274 3 33 cML_z8 rIL_z8 1092 40 299 0 0 = (1121351, 7858471) := by decide +kernel
private theorem hPK_z8_1 : pluckerChunk 209 65 65 27 274 3 33 cML_z8 rIL_z8 1092 40 259 1121351 7858471 = (6983910, 79779021) := by decide +kernel
private theorem hPK_z8_2 : pluckerChunk 209 65 65 27 274 3 33 cML_z8 rIL_z8 1092 40 219 6983910 79779021 = (13208229, 293270843) := by decide +kernel
private theorem hPK_z8_3 : pluckerChunk 209 65 65 27 274 3 33 cML_z8 rIL_z8 1092 40 179 13208229 293270843 = (17753869, 620513003) := by decide +kernel
private theorem hPK_z8_4 : pluckerChunk 209 65 65 27 274 3 33 cML_z8 rIL_z8 1092 40 139 17753869 620513003 = (20552309, 931390363) := by decide +kernel
private theorem hPK_z8_5 : pluckerChunk 209 65 65 27 274 3 33 cML_z8 rIL_z8 1092 40 99 20552309 931390363 = (21651110, 1094183654) := by decide +kernel
private theorem hPK_z8_6 : pluckerChunk 209 65 65 27 274 3 33 cML_z8 rIL_z8 1092 40 59 21651110 1094183654 = (21735649, 1109454869) := by decide +kernel
private theorem hPK_z8_7 : pluckerChunk 209 65 65 27 274 3 33 cML_z8 rIL_z8 1092 40 19 21735649 1109454869 = (21735649, 1109454869) := by decide +kernel
private theorem hPK_z8_8 : pluckerChunk 209 65 65 27 274 3 33 cML_z8 rIL_z8 1092 19 0 21735649 1109454869 = (21735649, 1109454869) := by decide +kernel
private theorem hPK_z8 : pluckerUGFast 209 65 65 27 274 3 = (21735649, 1109454869) := by
  apply pluckerUGFast_of_chunk hMF_z8 hsB_z8 hML_z8 hRL_z8
  rw [show 65 + 274 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_0]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_1]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_2]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_3]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_4]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_5]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_6]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_7]
  exact hPK_z8_8
private def cML_v8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 714, 741, 767, 792, 816, 839, 861, 882, 902, 921, 939, 956, 972, 987, 1001, 1014, 1026, 1037, 1047, 1056, 1064, 1071, 1077, 1082, 1086, 1089, 1091]
private def rIL_v8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem hMF_v8 : cFastB 65 65 27 274 65 65 = 1092 := by decide +kernel
private theorem hsB_v8 : Nat.sqrt 1092 = 33 := by decide +kernel
private theorem hML_v8 : buildCMid 65 65 27 274 (nmin (209 + 1) 65) 0 = cML_v8 := by decide +kernel
private theorem hRL_v8 : buildRInf 92 1092 200 1 = rIL_v8 := by decide +kernel
private theorem hTS_v8 : triStatsFast 209 65 65 27 = (193830, 23300186, 8058022) := by decide +kernel
private theorem hTR_v8_0 : triRankChunk 153 65 65 27 80 130 0 = 762757 := by decide +kernel
private theorem hTR_v8_1 : triRankChunk 153 65 65 27 80 50 762757 = 6291429 := by decide +kernel
private theorem hTR_v8_2 : triRankChunk 153 65 65 27 50 0 6291429 = 8608973 := by decide +kernel
private theorem hTR_v8 : triRankFastB 153 209 65 65 27 = 8608973 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_v8_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_v8_1]
  exact hTR_v8_2
private theorem hPK_v8_0 : pluckerChunk 209 65 65 27 274 92 33 cML_v8 rIL_v8 1092 40 299 0 0 = (591801, 56836239) := by decide +kernel
private theorem hPK_v8_1 : pluckerChunk 209 65 65 27 274 92 33 cML_v8 rIL_v8 1092 40 259 591801 56836239 = (3292902, 334873619) := by decide +kernel
private theorem hPK_v8_2 : pluckerChunk 209 65 65 27 274 92 33 cML_v8 rIL_v8 1092 40 219 3292902 334873619 = (5146387, 581813347) := by decide +kernel
private theorem hPK_v8_3 : pluckerChunk 209 65 65 27 274 92 33 cML_v8 rIL_v8 1092 40 179 5146387 581813347 = (5465248, 635504393) := by decide +kernel
private theorem hPK_v8_4 : pluckerChunk 209 65 65 27 274 92 33 cML_v8 rIL_v8 1092 40 139 5465248 635504393 = (5465248, 635504393) := by decide +kernel
private theorem hPK_v8_5 : pluckerChunk 209 65 65 27 274 92 33 cML_v8 rIL_v8 1092 40 99 5465248 635504393 = (5465248, 635504393) := by decide +kernel
private theorem hPK_v8_6 : pluckerChunk 209 65 65 27 274 92 33 cML_v8 rIL_v8 1092 40 59 5465248 635504393 = (5465248, 635504393) := by decide +kernel
private theorem hPK_v8_7 : pluckerChunk 209 65 65 27 274 92 33 cML_v8 rIL_v8 1092 40 19 5465248 635504393 = (5465248, 635504393) := by decide +kernel
private theorem hPK_v8_8 : pluckerChunk 209 65 65 27 274 92 33 cML_v8 rIL_v8 1092 19 0 5465248 635504393 = (5465248, 635504393) := by decide +kernel
private theorem hPK_v8 : pluckerUGFast 209 65 65 27 274 92 = (5465248, 635504393) := by
  apply pluckerUGFast_of_chunk hMF_v8 hsB_v8 hML_v8 hRL_v8
  rw [show 65 + 274 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_0]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_1]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_2]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_3]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_4]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_5]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_6]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_7]
  exact hPK_v8_8

theorem entry8_2031 : proved 2031 2600 sheet8 := by
  change skewCheck 2031 2600 699 3 ⟨153, 209, 65, 65, 27, 92, 335⟩ = true
  exact skewCheck_of_vals hTS_v8 hTR_v8 hPK_z8 hPK_v8 (by decide +kernel)

def sheet24 : Device := ⟨⟨116, 158, 48, 48, 20, 48, 299⟩, 349, 4⟩

private def cML_z24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 419, 438, 456, 473, 489, 504, 518, 531, 543, 554, 564, 573, 581, 588, 594, 599, 603, 606, 608]
private def rIL_z24 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595]
private theorem hMF_z24 : cFastB 48 48 20 206 48 48 = 609 := by decide +kernel
private theorem hsB_z24 : Nat.sqrt 609 = 24 := by decide +kernel
private theorem hML_z24 : buildCMid 48 48 20 206 (nmin (158 + 1) 48) 0 = cML_z24 := by decide +kernel
private theorem hRL_z24 : buildRInf 4 609 200 1 = rIL_z24 := by decide +kernel
private theorem hPK_z24_0 : pluckerChunk 158 48 48 20 206 4 24 cML_z24 rIL_z24 609 40 214 0 0 = (811951, 6512994) := by decide +kernel
private theorem hPK_z24_1 : pluckerChunk 158 48 48 20 206 4 24 cML_z24 rIL_z24 609 40 174 811951 6512994 = (3553075, 58007742) := by decide +kernel
private theorem hPK_z24_2 : pluckerChunk 158 48 48 20 206 4 24 cML_z24 rIL_z24 609 40 134 3553075 58007742 = (5502020, 161863084) := by decide +kernel
private theorem hPK_z24_3 : pluckerChunk 158 48 48 20 206 4 24 cML_z24 rIL_z24 609 40 94 5502020 161863084 = (6476681, 251123418) := by decide +kernel
private theorem hPK_z24_4 : pluckerChunk 158 48 48 20 206 4 24 cML_z24 rIL_z24 609 40 54 6476681 251123418 = (6632840, 270538480) := by decide +kernel
private theorem hPK_z24_5 : pluckerChunk 158 48 48 20 206 4 24 cML_z24 rIL_z24 609 40 14 6632840 270538480 = (6632840, 270538480) := by decide +kernel
private theorem hPK_z24_6 : pluckerChunk 158 48 48 20 206 4 24 cML_z24 rIL_z24 609 14 0 6632840 270538480 = (6632840, 270538480) := by decide +kernel
private theorem hPK_z24 : pluckerUGFast 158 48 48 20 206 4 = (6632840, 270538480) := by
  apply pluckerUGFast_of_chunk hMF_z24 hsB_z24 hML_z24 hRL_z24
  rw [show 48 + 206 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_z24_0]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_z24_1]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_z24_2]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_z24_3]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_z24_4]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_z24_5]
  exact hPK_z24_6
private def cML_v24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 419, 438, 456, 473, 489, 504, 518, 531, 543, 554, 564, 573, 581, 588, 594, 599, 603, 606, 608]
private def rIL_v24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588]
private theorem hMF_v24 : cFastB 48 48 20 206 48 48 = 609 := by decide +kernel
private theorem hsB_v24 : Nat.sqrt 609 = 24 := by decide +kernel
private theorem hML_v24 : buildCMid 48 48 20 206 (nmin (158 + 1) 48) 0 = cML_v24 := by decide +kernel
private theorem hRL_v24 : buildRInf 48 609 200 1 = rIL_v24 := by decide +kernel
private theorem hTS_v24 : triStatsFast 158 48 48 20 = (82215, 7449085, 2522450) := by decide +kernel
private theorem hTR_v24_0 : triRankChunk 116 48 48 20 80 79 0 = 586173 := by decide +kernel
private theorem hTR_v24_1 : triRankChunk 116 48 48 20 79 0 586173 = 2796153 := by decide +kernel
private theorem hTR_v24 : triRankFastB 116 158 48 48 20 = 2796153 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_v24_0]
  exact hTR_v24_1
private theorem hPK_v24_0 : pluckerChunk 158 48 48 20 206 48 24 cML_v24 rIL_v24 609 40 214 0 0 = (550151, 28632322) := by decide +kernel
private theorem hPK_v24_1 : pluckerChunk 158 48 48 20 206 48 24 cML_v24 rIL_v24 609 40 174 550151 28632322 = (2160415, 134766365) := by decide +kernel
private theorem hPK_v24_2 : pluckerChunk 158 48 48 20 206 48 24 cML_v24 rIL_v24 609 40 134 2160415 134766365 = (2867340, 207206430) := by decide +kernel
private theorem hPK_v24_3 : pluckerChunk 158 48 48 20 206 48 24 cML_v24 rIL_v24 609 40 94 2867340 207206430 = (2905068, 212298712) := by decide +kernel
private theorem hPK_v24_4 : pluckerChunk 158 48 48 20 206 48 24 cML_v24 rIL_v24 609 40 54 2905068 212298712 = (2905068, 212298712) := by decide +kernel
private theorem hPK_v24_5 : pluckerChunk 158 48 48 20 206 48 24 cML_v24 rIL_v24 609 40 14 2905068 212298712 = (2905068, 212298712) := by decide +kernel
private theorem hPK_v24_6 : pluckerChunk 158 48 48 20 206 48 24 cML_v24 rIL_v24 609 14 0 2905068 212298712 = (2905068, 212298712) := by decide +kernel
private theorem hPK_v24 : pluckerUGFast 158 48 48 20 206 48 = (2905068, 212298712) := by
  apply pluckerUGFast_of_chunk hMF_v24 hsB_v24 hML_v24 hRL_v24
  rw [show 48 + 206 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_v24_0]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_v24_1]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_v24_2]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_v24_3]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_v24_4]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_v24_5]
  exact hPK_v24_6

theorem entry24_2901 : proved 2901 3322 sheet24 := by
  change skewCheck 2901 3322 349 4 ⟨116, 158, 48, 48, 20, 48, 299⟩ = true
  exact skewCheck_of_vals hTS_v24 hTR_v24 hPK_z24 hPK_v24 (by decide +kernel)

def sheet40 : Device := ⟨⟨89, 122, 34, 34, 13, 23, 575⟩, 8500000, 11⟩

private def cML_z40 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_z40 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286]
private theorem hMF_z40 : cFastB 34 34 13 156 34 34 = 308 := by decide +kernel
private theorem hsB_z40 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem hML_z40 : buildCMid 34 34 13 156 (nmin (122 + 1) 34) 0 = cML_z40 := by decide +kernel
private theorem hRL_z40 : buildRInf 11 308 200 1 = rIL_z40 := by decide +kernel
private theorem hPK_z40_0 : pluckerChunk 122 34 34 13 156 11 17 cML_z40 rIL_z40 308 40 150 0 0 = (516961, 8159811) := by decide +kernel
private theorem hPK_z40_1 : pluckerChunk 122 34 34 13 156 11 17 cML_z40 rIL_z40 308 40 110 516961 8159811 = (1317306, 39539443) := by decide +kernel
private theorem hPK_z40_2 : pluckerChunk 122 34 34 13 156 11 17 cML_z40 rIL_z40 308 40 70 1317306 39539443 = (1625276, 63036338) := by decide +kernel
private theorem hPK_z40_3 : pluckerChunk 122 34 34 13 156 11 17 cML_z40 rIL_z40 308 40 30 1625276 63036338 = (1632863, 63850052) := by decide +kernel
private theorem hPK_z40_4 : pluckerChunk 122 34 34 13 156 11 17 cML_z40 rIL_z40 308 30 0 1632863 63850052 = (1632863, 63850052) := by decide +kernel
private theorem hPK_z40 : pluckerUGFast 122 34 34 13 156 11 = (1632863, 63850052) := by
  apply pluckerUGFast_of_chunk hMF_z40 hsB_z40 hML_z40 hRL_z40
  rw [show 34 + 156 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_z40_0]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_z40_1]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_z40_2]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_z40_3]
  exact hPK_z40_4
private def cML_v40 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_v40 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300]
private theorem hMF_v40 : cFastB 34 34 13 156 34 34 = 308 := by decide +kernel
private theorem hsB_v40 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem hML_v40 : buildCMid 34 34 13 156 (nmin (122 + 1) 34) 0 = cML_v40 := by decide +kernel
private theorem hRL_v40 : buildRInf 23 308 200 1 = rIL_v40 := by decide +kernel
private theorem hTS_v40 : triStatsFast 122 34 34 13 = (32648, 2260335, 701596) := by decide +kernel
private theorem hTR_v40_0 : triRankChunk 89 34 34 13 80 43 0 = 374577 := by decide +kernel
private theorem hTR_v40_1 : triRankChunk 89 34 34 13 43 0 374577 = 859754 := by decide +kernel
private theorem hTR_v40 : triRankFastB 89 122 34 34 13 = 859754 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 80 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_v40_0]
  exact hTR_v40_1
private theorem hPK_v40_0 : pluckerChunk 122 34 34 13 156 23 17 cML_v40 rIL_v40 308 40 150 0 0 = (450080, 12538781) := by decide +kernel
private theorem hPK_v40_1 : pluckerChunk 122 34 34 13 156 23 17 cML_v40 rIL_v40 308 40 110 450080 12538781 = (1096920, 45707461) := by decide +kernel
private theorem hPK_v40_2 : pluckerChunk 122 34 34 13 156 23 17 cML_v40 rIL_v40 308 40 70 1096920 45707461 = (1263115, 59959610) := by decide +kernel
private theorem hPK_v40_3 : pluckerChunk 122 34 34 13 156 23 17 cML_v40 rIL_v40 308 40 30 1263115 59959610 = (1263115, 59959610) := by decide +kernel
private theorem hPK_v40_4 : pluckerChunk 122 34 34 13 156 23 17 cML_v40 rIL_v40 308 30 0 1263115 59959610 = (1263115, 59959610) := by decide +kernel
private theorem hPK_v40 : pluckerUGFast 122 34 34 13 156 23 = (1263115, 59959610) := by
  apply pluckerUGFast_of_chunk hMF_v40 hsB_v40 hML_v40 hRL_v40
  rw [show 34 + 156 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_v40_0]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_v40_1]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_v40_2]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_v40_3]
  exact hPK_v40_4

theorem entry40_2601 : proved 2601 2900 sheet40 := by
  change skewCheck 2601 2900 8500000 11 ⟨89, 122, 34, 34, 13, 23, 575⟩ = true
  exact skewCheck_of_vals hTS_v40 hTR_v40 hPK_z40 hPK_v40 (by decide +kernel)

def sheet56 : Device := ⟨⟨73, 100, 29, 29, 10, 9, 159⟩, 8500000, 10⟩

private def cML_z56 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_z56 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215]
private theorem hMF_z56 : cFastB 29 29 10 129 29 29 = 220 := by decide +kernel
private theorem hsB_z56 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem hML_z56 : buildCMid 29 29 10 129 (nmin (100 + 1) 29) 0 = cML_z56 := by decide +kernel
private theorem hRL_z56 : buildRInf 10 220 200 1 = rIL_z56 := by decide +kernel
private theorem hPK_z56_0 : pluckerChunk 100 29 29 10 129 10 14 cML_z56 rIL_z56 220 40 118 0 0 = (341302, 5521339) := by decide +kernel
private theorem hPK_z56_1 : pluckerChunk 100 29 29 10 129 10 14 cML_z56 rIL_z56 220 40 78 341302 5521339 = (708102, 20894539) := by decide +kernel
private theorem hPK_z56_2 : pluckerChunk 100 29 29 10 129 10 14 cML_z56 rIL_z56 220 40 38 708102 20894539 = (761857, 24851998) := by decide +kernel
private theorem hPK_z56_3 : pluckerChunk 100 29 29 10 129 10 14 cML_z56 rIL_z56 220 38 0 761857 24851998 = (761857, 24851998) := by decide +kernel
private theorem hPK_z56 : pluckerUGFast 100 29 29 10 129 10 = (761857, 24851998) := by
  apply pluckerUGFast_of_chunk hMF_z56 hsB_z56 hML_z56 hRL_z56
  rw [show 29 + 129 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_z56_0]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_z56_1]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_z56_2]
  exact hPK_z56_3
private def cML_v56 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_v56 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207]
private theorem hMF_v56 : cFastB 29 29 10 129 29 29 = 220 := by decide +kernel
private theorem hsB_v56 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem hML_v56 : buildCMid 29 29 10 129 (nmin (100 + 1) 29) 0 = cML_v56 := by decide +kernel
private theorem hRL_v56 : buildRInf 9 220 200 1 = rIL_v56 := by decide +kernel
private theorem hTS_v56 : triStatsFast 100 29 29 10 = (19030, 1084710, 342540) := by decide +kernel
private theorem hTR_v56_0 : triRankChunk 73 29 29 10 80 21 0 = 319349 := by decide +kernel
private theorem hTR_v56_1 : triRankChunk 73 29 29 10 21 0 319349 = 409859 := by decide +kernel
private theorem hTR_v56 : triRankFastB 73 100 29 29 10 = 409859 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_v56_0]
  exact hTR_v56_1
private theorem hPK_v56_0 : pluckerChunk 100 29 29 10 129 9 14 cML_v56 rIL_v56 220 40 118 0 0 = (346303, 5239011) := by decide +kernel
private theorem hPK_v56_1 : pluckerChunk 100 29 29 10 129 9 14 cML_v56 rIL_v56 220 40 78 346303 5239011 = (723343, 20627171) := by decide +kernel
private theorem hPK_v56_2 : pluckerChunk 100 29 29 10 129 9 14 cML_v56 rIL_v56 220 40 38 723343 20627171 = (782938, 24963207) := by decide +kernel
private theorem hPK_v56_3 : pluckerChunk 100 29 29 10 129 9 14 cML_v56 rIL_v56 220 38 0 782938 24963207 = (782938, 24963207) := by decide +kernel
private theorem hPK_v56 : pluckerUGFast 100 29 29 10 129 9 = (782938, 24963207) := by
  apply pluckerUGFast_of_chunk hMF_v56 hsB_v56 hML_v56 hRL_v56
  rw [show 29 + 129 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_v56_0]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_v56_1]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_v56_2]
  exact hPK_v56_3

theorem entry56_2901 : proved 2901 3322 sheet56 := by
  change skewCheck 2901 3322 8500000 10 ⟨73, 100, 29, 29, 10, 9, 159⟩ = true
  exact skewCheck_of_vals hTS_v56 hTR_v56 hPK_z56 hPK_v56 (by decide +kernel)

def sheet72 : Device := ⟨⟨56, 77, 22, 22, 9, 15, 176⟩, 189, 0⟩

private def cML_z72 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_z72 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132]
private theorem hMF_z72 : cFastB 22 22 9 99 22 22 = 140 := by decide +kernel
private theorem hsB_z72 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_z72 : buildCMid 22 22 9 99 (nmin (77 + 1) 22) 0 = cML_z72 := by decide +kernel
private theorem hRL_z72 : buildRInf 0 140 200 1 = rIL_z72 := by decide +kernel
private theorem hPK_z72_0 : pluckerChunk 77 22 22 9 99 0 11 cML_z72 rIL_z72 140 40 81 0 0 = (220837, 1377794) := by decide +kernel
private theorem hPK_z72_1 : pluckerChunk 77 22 22 9 99 0 11 cML_z72 rIL_z72 140 40 41 220837 1377794 = (398910, 6881711) := by decide +kernel
private theorem hPK_z72_2 : pluckerChunk 77 22 22 9 99 0 11 cML_z72 rIL_z72 140 40 1 398910 6881711 = (410810, 7596788) := by decide +kernel
private theorem hPK_z72_3 : pluckerChunk 77 22 22 9 99 0 11 cML_z72 rIL_z72 140 1 0 410810 7596788 = (410810, 7596788) := by decide +kernel
private theorem hPK_z72 : pluckerUGFast 77 22 22 9 99 0 = (410810, 7596788) := by
  apply pluckerUGFast_of_chunk hMF_z72 hsB_z72 hML_z72 hRL_z72
  rw [show 22 + 99 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z72_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z72_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z72_2]
  exact hPK_z72_3
private def cML_v72 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_v72 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127]
private theorem hMF_v72 : cFastB 22 22 9 99 22 22 = 140 := by decide +kernel
private theorem hsB_v72 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_v72 : buildCMid 22 22 9 99 (nmin (77 + 1) 22) 0 = cML_v72 := by decide +kernel
private theorem hRL_v72 : buildRInf 15 140 200 1 = rIL_v72 := by decide +kernel
private theorem hTS_v72 : triStatsFast 77 22 22 9 = (9380, 411005, 130905) := by decide +kernel
private theorem hTR_v72_0 : triRankChunk 56 22 22 9 78 0 0 = 154960 := by decide +kernel
private theorem hTR_v72 : triRankFastB 56 77 22 22 9 = 154960 := by
  apply triRankFastB_of_chunk
  exact hTR_v72_0
private theorem hPK_v72_0 : pluckerChunk 77 22 22 9 99 15 11 cML_v72 rIL_v72 140 40 81 0 0 = (157705, 3660799) := by decide +kernel
private theorem hPK_v72_1 : pluckerChunk 77 22 22 9 99 15 11 cML_v72 rIL_v72 140 40 41 157705 3660799 = (226130, 6870891) := by decide +kernel
private theorem hPK_v72_2 : pluckerChunk 77 22 22 9 99 15 11 cML_v72 rIL_v72 140 40 1 226130 6870891 = (226130, 6870891) := by decide +kernel
private theorem hPK_v72_3 : pluckerChunk 77 22 22 9 99 15 11 cML_v72 rIL_v72 140 1 0 226130 6870891 = (226130, 6870891) := by decide +kernel
private theorem hPK_v72 : pluckerUGFast 77 22 22 9 99 15 = (226130, 6870891) := by
  apply pluckerUGFast_of_chunk hMF_v72 hsB_v72 hML_v72 hRL_v72
  rw [show 22 + 99 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v72_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v72_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v72_2]
  exact hPK_v72_3

theorem entry72_3001 : proved 3001 3322 sheet72 := by
  change skewCheck 3001 3322 189 0 ⟨56, 77, 22, 22, 9, 15, 176⟩ = true
  exact skewCheck_of_vals hTS_v72 hTR_v72 hPK_z72 hPK_v72 (by decide +kernel)

def sheet88 : Device := ⟨⟨48, 66, 18, 18, 7, 12, 285⟩, 287, 0⟩

private def cML_z88 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_z88 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem hMF_z88 : cFastB 18 18 7 84 18 18 = 96 := by decide +kernel
private theorem hsB_z88 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem hML_z88 : buildCMid 18 18 7 84 (nmin (66 + 1) 18) 0 = cML_z88 := by decide +kernel
private theorem hRL_z88 : buildRInf 0 96 200 1 = rIL_z88 := by decide +kernel
private theorem hPK_z88_0 : pluckerChunk 66 18 18 7 84 0 9 cML_z88 rIL_z88 96 40 62 0 0 = (137143, 1039000) := by decide +kernel
private theorem hPK_z88_1 : pluckerChunk 66 18 18 7 84 0 9 cML_z88 rIL_z88 96 40 22 137143 1039000 = (207659, 3351760) := by decide +kernel
private theorem hPK_z88_2 : pluckerChunk 66 18 18 7 84 0 9 cML_z88 rIL_z88 96 22 0 207659 3351760 = (207808, 3360942) := by decide +kernel
private theorem hPK_z88 : pluckerUGFast 66 18 18 7 84 0 = (207808, 3360942) := by
  apply pluckerUGFast_of_chunk hMF_z88 hsB_z88 hML_z88 hRL_z88
  rw [show 18 + 84 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_z88_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_z88_1]
  exact hPK_z88_2
private def cML_v88 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_v88 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91]
private theorem hMF_v88 : cFastB 18 18 7 84 18 18 = 96 := by decide +kernel
private theorem hsB_v88 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem hML_v88 : buildCMid 18 18 7 84 (nmin (66 + 1) 18) 0 = cML_v88 := by decide +kernel
private theorem hRL_v88 : buildRInf 12 96 200 1 = rIL_v88 := by decide +kernel
private theorem hTS_v88 : triStatsFast 66 18 18 7 = (5568, 207976, 63080) := by decide +kernel
private theorem hTR_v88_0 : triRankChunk 48 18 18 7 67 0 0 = 79672 := by decide +kernel
private theorem hTR_v88 : triRankFastB 48 66 18 18 7 = 79672 := by
  apply triRankFastB_of_chunk
  exact hTR_v88_0
private theorem hPK_v88_0 : pluckerChunk 66 18 18 7 84 12 9 cML_v88 rIL_v88 96 40 62 0 0 = (97178, 2079514) := by decide +kernel
private theorem hPK_v88_1 : pluckerChunk 66 18 18 7 84 12 9 cML_v88 rIL_v88 96 40 22 97178 2079514 = (119768, 3080268) := by decide +kernel
private theorem hPK_v88_2 : pluckerChunk 66 18 18 7 84 12 9 cML_v88 rIL_v88 96 22 0 119768 3080268 = (119768, 3080268) := by decide +kernel
private theorem hPK_v88 : pluckerUGFast 66 18 18 7 84 12 = (119768, 3080268) := by
  apply pluckerUGFast_of_chunk hMF_v88 hsB_v88 hML_v88 hRL_v88
  rw [show 18 + 84 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_v88_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_v88_1]
  exact hPK_v88_2

theorem entry88_3001 : proved 3001 3322 sheet88 := by
  change skewCheck 3001 3322 287 0 ⟨48, 66, 18, 18, 7, 12, 285⟩ = true
  exact skewCheck_of_vals hTS_v88 hTR_v88 hPK_z88 hPK_v88 (by decide +kernel)

def sheet104 : Device := ⟨⟨41, 56, 16, 16, 5, 1, 140⟩, 25000, 5⟩

private def cML_z104 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 62, 66, 69, 71]
private def rIL_z104 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65]
private theorem hMF_z104 : cFastB 16 16 5 72 16 16 = 72 := by decide +kernel
private theorem hsB_z104 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem hML_z104 : buildCMid 16 16 5 72 (nmin (56 + 1) 16) 0 = cML_z104 := by decide +kernel
private theorem hRL_z104 : buildRInf 5 72 200 1 = rIL_z104 := by decide +kernel
private theorem hPK_z104_0 : pluckerChunk 56 16 16 5 72 5 8 cML_z104 rIL_z104 72 40 48 0 0 = (70508, 1050906) := by decide +kernel
private theorem hPK_z104_1 : pluckerChunk 56 16 16 5 72 5 8 cML_z104 rIL_z104 72 40 8 70508 1050906 = (82080, 1488765) := by decide +kernel
private theorem hPK_z104_2 : pluckerChunk 56 16 16 5 72 5 8 cML_z104 rIL_z104 72 8 0 82080 1488765 = (82080, 1488765) := by decide +kernel
private theorem hPK_z104 : pluckerUGFast 56 16 16 5 72 5 = (82080, 1488765) := by
  apply pluckerUGFast_of_chunk hMF_z104 hsB_z104 hML_z104 hRL_z104
  rw [show 16 + 72 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_z104_0]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_z104_1]
  exact hPK_z104_2
private def cML_v104 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 62, 66, 69, 71]
private def rIL_v104 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_v104 : cFastB 16 16 5 72 16 16 = 72 := by decide +kernel
private theorem hsB_v104 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem hML_v104 : buildCMid 16 16 5 72 (nmin (56 + 1) 16) 0 = cML_v104 := by decide +kernel
private theorem hRL_v104 : buildRInf 1 72 200 1 = rIL_v104 := by decide +kernel
private theorem hTS_v104 : triStatsFast 56 16 16 5 = (3528, 112362, 34261) := by decide +kernel
private theorem hTR_v104_0 : triRankChunk 41 16 16 5 57 0 0 = 43377 := by decide +kernel
private theorem hTR_v104 : triRankFastB 41 56 16 16 5 = 43377 := by
  apply triRankFastB_of_chunk
  exact hTR_v104_0
private theorem hPK_v104_0 : pluckerChunk 56 16 16 5 72 1 8 cML_v104 rIL_v104 72 40 48 0 0 = (82285, 822763) := by decide +kernel
private theorem hPK_v104_1 : pluckerChunk 56 16 16 5 72 1 8 cML_v104 rIL_v104 72 40 8 82285 822763 = (103434, 1529882) := by decide +kernel
private theorem hPK_v104_2 : pluckerChunk 56 16 16 5 72 1 8 cML_v104 rIL_v104 72 8 0 103434 1529882 = (103434, 1529882) := by decide +kernel
private theorem hPK_v104 : pluckerUGFast 56 16 16 5 72 1 = (103434, 1529882) := by
  apply pluckerUGFast_of_chunk hMF_v104 hsB_v104 hML_v104 hRL_v104
  rw [show 16 + 72 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_v104_0]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_v104_1]
  exact hPK_v104_2

theorem entry104_3201 : proved 3201 3322 sheet104 := by
  change skewCheck 3201 3322 25000 5 ⟨41, 56, 16, 16, 5, 1, 140⟩ = true
  exact skewCheck_of_vals hTS_v104 hTR_v104 hPK_z104 hPK_v104 (by decide +kernel)

def sheet120 : Device := ⟨⟨31, 42, 12, 12, 5, 1, 164⟩, 155, 0⟩

private def cML_z120 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_z120 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_z120 : cFastB 12 12 5 54 12 12 = 48 := by decide +kernel
private theorem hsB_z120 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem hML_z120 : buildCMid 12 12 5 54 (nmin (42 + 1) 12) 0 = cML_z120 := by decide +kernel
private theorem hRL_z120 : buildRInf 0 48 200 1 = rIL_z120 := by decide +kernel
private theorem hPK_z120_0 : pluckerChunk 42 12 12 5 54 0 6 cML_z120 rIL_z120 48 40 26 0 0 = (39649, 356679) := by decide +kernel
private theorem hPK_z120_1 : pluckerChunk 42 12 12 5 54 0 6 cML_z120 rIL_z120 48 26 0 39649 356679 = (42428, 441579) := by decide +kernel
private theorem hPK_z120 : pluckerUGFast 42 12 12 5 54 0 = (42428, 441579) := by
  apply pluckerUGFast_of_chunk hMF_z120 hsB_z120 hML_z120 hRL_z120
  rw [show 12 + 54 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_z120_0]
  exact hPK_z120_1
private def cML_v120 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_v120 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46]
private theorem hMF_v120 : cFastB 12 12 5 54 12 12 = 48 := by decide +kernel
private theorem hsB_v120 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem hML_v120 : buildCMid 12 12 5 54 (nmin (42 + 1) 12) 0 = cML_v120 := by decide +kernel
private theorem hRL_v120 : buildRInf 1 48 200 1 = rIL_v120 := by decide +kernel
private theorem hTS_v120 : triStatsFast 42 12 12 5 = (1776, 42428, 13409) := by decide +kernel
private theorem hTR_v120_0 : triRankChunk 31 12 12 5 43 0 0 = 16755 := by decide +kernel
private theorem hTR_v120 : triRankFastB 31 42 12 12 5 = 16755 := by
  apply triRankFastB_of_chunk
  exact hTR_v120_0
private theorem hPK_v120_0 : pluckerChunk 42 12 12 5 54 1 6 cML_v120 rIL_v120 48 40 26 0 0 = (36679, 382975) := by decide +kernel
private theorem hPK_v120_1 : pluckerChunk 42 12 12 5 54 1 6 cML_v120 rIL_v120 48 26 0 36679 382975 = (38416, 438945) := by decide +kernel
private theorem hPK_v120 : pluckerUGFast 42 12 12 5 54 1 = (38416, 438945) := by
  apply pluckerUGFast_of_chunk hMF_v120 hsB_v120 hML_v120 hRL_v120
  rw [show 12 + 54 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_v120_0]
  exact hPK_v120_1

theorem entry120_2901 : proved 2901 3322 sheet120 := by
  change skewCheck 2901 3322 155 0 ⟨31, 42, 12, 12, 5, 1, 164⟩ = true
  exact skewCheck_of_vals hTS_v120 hTR_v120 hPK_z120 hPK_v120 (by decide +kernel)


end Koala7039.Projection.Cases
