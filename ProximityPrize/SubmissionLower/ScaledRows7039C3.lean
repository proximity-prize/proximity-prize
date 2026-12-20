import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet3 : Device := ⟨⟨169, 231, 70, 70, 29, 99, 490⟩, 599, 5⟩

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 825, 854, 882, 909, 935, 960, 984, 1007, 1029, 1050, 1070, 1089, 1107, 1124, 1140, 1155, 1169, 1182, 1194, 1205, 1215, 1224, 1232, 1239, 1245, 1250, 1254, 1257, 1259]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251]
private theorem hMF_z3 : cFastB 70 70 29 301 70 70 = 1260 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 1260 = 35 := by decide +kernel
private theorem hML_z3 : buildCMid 70 70 29 301 (nmin (231 + 1) 70) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 5 1260 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 231 70 70 29 301 5 35 cML_z3 rIL_z3 1260 40 331 0 0 = (1240351, 11168953) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 231 70 70 29 301 5 35 cML_z3 rIL_z3 1260 40 291 1240351 11168953 = (8181067, 106373963) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 231 70 70 29 301 5 35 cML_z3 rIL_z3 1260 40 251 8181067 106373963 = (16369039, 385096898) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 231 70 70 29 301 5 35 cML_z3 rIL_z3 1260 40 211 16369039 385096898 = (22647136, 832586314) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 231 70 70 29 301 5 35 cML_z3 rIL_z3 1260 40 171 22647136 832586314 = (26909296, 1304529514) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 231 70 70 29 301 5 35 cML_z3 rIL_z3 1260 40 131 26909296 1304529514 = (29157647, 1640029079) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 231 70 70 29 301 5 35 cML_z3 rIL_z3 1260 40 91 29157647 1640029079 = (29686757, 1737681284) := by decide +kernel
private theorem hPK_z3_7 : pluckerChunk 231 70 70 29 301 5 35 cML_z3 rIL_z3 1260 40 51 29686757 1737681284 = (29688979, 1738170792) := by decide +kernel
private theorem hPK_z3_8 : pluckerChunk 231 70 70 29 301 5 35 cML_z3 rIL_z3 1260 40 11 29688979 1738170792 = (29688979, 1738170792) := by decide +kernel
private theorem hPK_z3_9 : pluckerChunk 231 70 70 29 301 5 35 cML_z3 rIL_z3 1260 11 0 29688979 1738170792 = (29688979, 1738170792) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 231 70 70 29 301 5 = (29688979, 1738170792) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 70 + 301 = 40 + 331 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 331 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_6]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_7]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_8]
  exact hPK_z3_9
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 825, 854, 882, 909, 935, 960, 984, 1007, 1029, 1050, 1070, 1089, 1107, 1124, 1140, 1155, 1169, 1182, 1194, 1205, 1215, 1224, 1232, 1239, 1245, 1250, 1254, 1257, 1259]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200]
private theorem hMF_v3 : cFastB 70 70 29 301 70 70 = 1260 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 1260 = 35 := by decide +kernel
private theorem hML_v3 : buildCMid 70 70 29 301 (nmin (231 + 1) 70) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 99 1260 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 231 70 70 29 = (248220, 32873505, 11121865) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 169 70 70 29 80 152 0 = 754513 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 169 70 70 29 80 72 754513 = 6669060 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 169 70 70 29 72 0 6669060 = 12216735 := by decide +kernel
private theorem hTR_v3 : triRankFastB 169 231 70 70 29 = 12216735 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 80 + 152 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 152 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 231 70 70 29 301 99 35 cML_v3 rIL_v3 1260 40 331 0 0 = (681051, 70169181) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 231 70 70 29 301 99 35 cML_v3 rIL_v3 1260 40 291 681051 70169181 = (4116355, 443247156) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 231 70 70 29 301 99 35 cML_v3 rIL_v3 1260 40 251 4116355 443247156 = (7105955, 851380556) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 231 70 70 29 301 99 35 cML_v3 rIL_v3 1260 40 211 7105955 851380556 = (8117971, 1027887453) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 231 70 70 29 301 99 35 cML_v3 rIL_v3 1260 40 171 8117971 1027887453 = (8138515, 1032222576) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 231 70 70 29 301 99 35 cML_v3 rIL_v3 1260 40 131 8138515 1032222576 = (8138515, 1032222576) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 231 70 70 29 301 99 35 cML_v3 rIL_v3 1260 40 91 8138515 1032222576 = (8138515, 1032222576) := by decide +kernel
private theorem hPK_v3_7 : pluckerChunk 231 70 70 29 301 99 35 cML_v3 rIL_v3 1260 40 51 8138515 1032222576 = (8138515, 1032222576) := by decide +kernel
private theorem hPK_v3_8 : pluckerChunk 231 70 70 29 301 99 35 cML_v3 rIL_v3 1260 40 11 8138515 1032222576 = (8138515, 1032222576) := by decide +kernel
private theorem hPK_v3_9 : pluckerChunk 231 70 70 29 301 99 35 cML_v3 rIL_v3 1260 11 0 8138515 1032222576 = (8138515, 1032222576) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 231 70 70 29 301 99 = (8138515, 1032222576) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 70 + 301 = 40 + 331 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 331 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_6]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_7]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_8]
  exact hPK_v3_9

theorem entry3_2031 : proved 2031 2600 sheet3 := by
  change skewCheck 2031 2600 599 5 ⟨169, 231, 70, 70, 29, 99, 490⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

def sheet19 : Device := ⟨⟨133, 182, 54, 54, 22, 76, 358⟩, 524, 2⟩

private def cML_z19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 528, 549, 569, 588, 606, 623, 639, 654, 668, 681, 693, 704, 714, 723, 731, 738, 744, 749, 753, 756, 758]
private def rIL_z19 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747]
private theorem hMF_z19 : cFastB 54 54 22 236 54 54 = 759 := by decide +kernel
private theorem hsB_z19 : Nat.sqrt 759 = 27 := by decide +kernel
private theorem hML_z19 : buildCMid 54 54 22 236 (nmin (182 + 1) 54) 0 = cML_z19 := by decide +kernel
private theorem hRL_z19 : buildRInf 2 759 200 1 = rIL_z19 := by decide +kernel
private theorem hPK_z19_0 : pluckerChunk 182 54 54 22 236 2 27 cML_z19 rIL_z19 759 40 250 0 0 = (966651, 5813106) := by decide +kernel
private theorem hPK_z19_1 : pluckerChunk 182 54 54 22 236 2 27 cML_z19 rIL_z19 759 40 210 966651 5813106 = (4972411, 60367658) := by decide +kernel
private theorem hPK_z19_2 : pluckerChunk 182 54 54 22 236 2 27 cML_z19 rIL_z19 759 40 170 4972411 60367658 = (8376969, 205534118) := by decide +kernel
private theorem hPK_z19_3 : pluckerChunk 182 54 54 22 236 2 27 cML_z19 rIL_z19 759 40 130 8376969 205534118 = (10573509, 384847218) := by decide +kernel
private theorem hPK_z19_4 : pluckerChunk 182 54 54 22 236 2 27 cML_z19 rIL_z19 759 40 90 10573509 384847218 = (11561773, 502732241) := by decide +kernel
private theorem hPK_z19_5 : pluckerChunk 182 54 54 22 236 2 27 cML_z19 rIL_z19 759 40 50 11561773 502732241 = (11674053, 519730340) := by decide +kernel
private theorem hPK_z19_6 : pluckerChunk 182 54 54 22 236 2 27 cML_z19 rIL_z19 759 40 10 11674053 519730340 = (11674053, 519730340) := by decide +kernel
private theorem hPK_z19_7 : pluckerChunk 182 54 54 22 236 2 27 cML_z19 rIL_z19 759 10 0 11674053 519730340 = (11674053, 519730340) := by decide +kernel
private theorem hPK_z19 : pluckerUGFast 182 54 54 22 236 2 = (11674053, 519730340) := by
  apply pluckerUGFast_of_chunk hMF_z19 hsB_z19 hML_z19 hRL_z19
  rw [show 54 + 236 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_z19_0]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_z19_1]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_z19_2]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_z19_3]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_z19_4]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_z19_5]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_z19_6]
  exact hPK_z19_7
private def cML_v19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 528, 549, 569, 588, 606, 623, 639, 654, 668, 681, 693, 704, 714, 723, 731, 738, 744, 749, 753, 756, 758]
private def rIL_v19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721]
private theorem hMF_v19 : cFastB 54 54 22 236 54 54 = 759 := by decide +kernel
private theorem hsB_v19 : Nat.sqrt 759 = 27 := by decide +kernel
private theorem hML_v19 : buildCMid 54 54 22 236 (nmin (182 + 1) 54) 0 = cML_v19 := by decide +kernel
private theorem hRL_v19 : buildRInf 76 759 200 1 = rIL_v19 := by decide +kernel
private theorem hTS_v19 : triStatsFast 182 54 54 22 = (118404, 12322112, 4081396) := by decide +kernel
private theorem hTR_v19_0 : triRankChunk 133 54 54 22 80 103 0 = 595040 := by decide +kernel
private theorem hTR_v19_1 : triRankChunk 133 54 54 22 80 23 595040 = 4335364 := by decide +kernel
private theorem hTR_v19_2 : triRankChunk 133 54 54 22 23 0 4335364 = 4603314 := by decide +kernel
private theorem hTR_v19 : triRankFastB 133 182 54 54 22 = 4603314 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_v19_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_v19_1]
  exact hTR_v19_2
private theorem hPK_v19_0 : pluckerChunk 182 54 54 22 236 76 27 cML_v19 rIL_v19 759 40 250 0 0 = (526351, 42133194) := by decide +kernel
private theorem hPK_v19_1 : pluckerChunk 182 54 54 22 236 76 27 cML_v19 rIL_v19 759 40 210 526351 42133194 = (2350299, 207993606) := by decide +kernel
private theorem hPK_v19_2 : pluckerChunk 182 54 54 22 236 76 27 cML_v19 rIL_v19 759 40 170 2350299 207993606 = (3178560, 311825707) := by decide +kernel
private theorem hPK_v19_3 : pluckerChunk 182 54 54 22 236 76 27 cML_v19 rIL_v19 759 40 130 3178560 311825707 = (3217134, 317949487) := by decide +kernel
private theorem hPK_v19_4 : pluckerChunk 182 54 54 22 236 76 27 cML_v19 rIL_v19 759 40 90 3217134 317949487 = (3217134, 317949487) := by decide +kernel
private theorem hPK_v19_5 : pluckerChunk 182 54 54 22 236 76 27 cML_v19 rIL_v19 759 40 50 3217134 317949487 = (3217134, 317949487) := by decide +kernel
private theorem hPK_v19_6 : pluckerChunk 182 54 54 22 236 76 27 cML_v19 rIL_v19 759 40 10 3217134 317949487 = (3217134, 317949487) := by decide +kernel
private theorem hPK_v19_7 : pluckerChunk 182 54 54 22 236 76 27 cML_v19 rIL_v19 759 10 0 3217134 317949487 = (3217134, 317949487) := by decide +kernel
private theorem hPK_v19 : pluckerUGFast 182 54 54 22 236 76 = (3217134, 317949487) := by
  apply pluckerUGFast_of_chunk hMF_v19 hsB_v19 hML_v19 hRL_v19
  rw [show 54 + 236 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_v19_0]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_v19_1]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_v19_2]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_v19_3]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_v19_4]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_v19_5]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_v19_6]
  exact hPK_v19_7

theorem entry19_2901 : proved 2901 3349 sheet19 := by
  change skewCheck 2901 3349 524 2 ⟨133, 182, 54, 54, 22, 76, 358⟩ = true
  exact skewCheck_of_vals hTS_v19 hTR_v19 hPK_z19 hPK_v19 (by decide +kernel)


theorem entry19_3001 : proved 3001 3349 sheet19 := by
  change skewCheck 3001 3349 524 2 ⟨133, 182, 54, 54, 22, 76, 358⟩ = true
  exact skewCheck_of_vals hTS_v19 hTR_v19 hPK_z19 hPK_v19 (by decide +kernel)


theorem entry19_3201 : proved 3201 3349 sheet19 := by
  change skewCheck 3201 3349 524 2 ⟨133, 182, 54, 54, 22, 76, 358⟩ = true
  exact skewCheck_of_vals hTS_v19 hTR_v19 hPK_z19 hPK_v19 (by decide +kernel)

def sheet35 : Device := ⟨⟨95, 130, 38, 38, 13, 12, 129⟩, 8500000, 13⟩

private def cML_z35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 273, 286, 298, 309, 319, 328, 336, 343, 349, 354, 358, 361, 363]
private def rIL_z35 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352]
private theorem hMF_z35 : cFastB 38 38 13 168 38 38 = 364 := by decide +kernel
private theorem hsB_z35 : Nat.sqrt 364 = 19 := by decide +kernel
private theorem hML_z35 : buildCMid 38 38 13 168 (nmin (130 + 1) 38) 0 = cML_z35 := by decide +kernel
private theorem hRL_z35 : buildRInf 13 364 200 1 = rIL_z35 := by decide +kernel
private theorem hPK_z35_0 : pluckerChunk 130 38 38 13 168 13 19 cML_z35 rIL_z35 364 40 166 0 0 = (569420, 9874562) := by decide +kernel
private theorem hPK_z35_1 : pluckerChunk 130 38 38 13 168 13 19 cML_z35 rIL_z35 364 40 126 569420 9874562 = (1618083, 50163391) := by decide +kernel
private theorem hPK_z35_2 : pluckerChunk 130 38 38 13 168 13 19 cML_z35 rIL_z35 364 40 86 1618083 50163391 = (2084528, 85821599) := by decide +kernel
private theorem hPK_z35_3 : pluckerChunk 130 38 38 13 168 13 19 cML_z35 rIL_z35 364 40 46 2084528 85821599 = (2116503, 89271115) := by decide +kernel
private theorem hPK_z35_4 : pluckerChunk 130 38 38 13 168 13 19 cML_z35 rIL_z35 364 40 6 2116503 89271115 = (2116503, 89271115) := by decide +kernel
private theorem hPK_z35_5 : pluckerChunk 130 38 38 13 168 13 19 cML_z35 rIL_z35 364 6 0 2116503 89271115 = (2116503, 89271115) := by decide +kernel
private theorem hPK_z35 : pluckerUGFast 130 38 38 13 168 13 = (2116503, 89271115) := by
  apply pluckerUGFast_of_chunk hMF_z35 hsB_z35 hML_z35 hRL_z35
  rw [show 38 + 168 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_z35_0]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_z35_1]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_z35_2]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_z35_3]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_z35_4]
  exact hPK_z35_5
private def cML_v35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 273, 286, 298, 309, 319, 328, 336, 343, 349, 354, 358, 361, 363]
private def rIL_v35 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342]
private theorem hMF_v35 : cFastB 38 38 13 168 38 38 = 364 := by decide +kernel
private theorem hsB_v35 : Nat.sqrt 364 = 19 := by decide +kernel
private theorem hML_v35 : buildCMid 38 38 13 168 (nmin (130 + 1) 38) 0 = cML_v35 := by decide +kernel
private theorem hRL_v35 : buildRInf 12 364 200 1 = rIL_v35 := by decide +kernel
private theorem hTS_v35 : triStatsFast 130 38 38 13 = (40768, 3024021, 962234) := by decide +kernel
private theorem hTR_v35_0 : triRankChunk 95 38 38 13 80 51 0 = 421781 := by decide +kernel
private theorem hTR_v35_1 : triRankChunk 95 38 38 13 51 0 421781 = 1139680 := by decide +kernel
private theorem hTR_v35 : triRankFastB 95 130 38 38 13 = 1139680 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_v35_0]
  exact hTR_v35_1
private theorem hPK_v35_0 : pluckerChunk 130 38 38 13 168 12 19 cML_v35 rIL_v35 364 40 166 0 0 = (575162, 9397773) := by decide +kernel
private theorem hPK_v35_1 : pluckerChunk 130 38 38 13 168 12 19 cML_v35 rIL_v35 364 40 126 575162 9397773 = (1640461, 49129046) := by decide +kernel
private theorem hPK_v35_2 : pluckerChunk 130 38 38 13 168 12 19 cML_v35 rIL_v35 364 40 86 1640461 49129046 = (2123662, 85560459) := by decide +kernel
private theorem hPK_v35_3 : pluckerChunk 130 38 38 13 168 12 19 cML_v35 rIL_v35 364 40 46 2123662 85560459 = (2161194, 89571371) := by decide +kernel
private theorem hPK_v35_4 : pluckerChunk 130 38 38 13 168 12 19 cML_v35 rIL_v35 364 40 6 2161194 89571371 = (2161194, 89571371) := by decide +kernel
private theorem hPK_v35_5 : pluckerChunk 130 38 38 13 168 12 19 cML_v35 rIL_v35 364 6 0 2161194 89571371 = (2161194, 89571371) := by decide +kernel
private theorem hPK_v35 : pluckerUGFast 130 38 38 13 168 12 = (2161194, 89571371) := by
  apply pluckerUGFast_of_chunk hMF_v35 hsB_v35 hML_v35 hRL_v35
  rw [show 38 + 168 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_v35_0]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_v35_1]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_v35_2]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_v35_3]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_v35_4]
  exact hPK_v35_5

theorem entry35_2901 : proved 2901 3349 sheet35 := by
  change skewCheck 2901 3349 8500000 13 ⟨95, 130, 38, 38, 13, 12, 129⟩ = true
  exact skewCheck_of_vals hTS_v35 hTR_v35 hPK_z35 hPK_v35 (by decide +kernel)

def sheet51 : Device := ⟨⟨80, 109, 32, 32, 11, 10, 142⟩, 25000, 11⟩

private def cML_z51 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_z51 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem hMF_z51 : cFastB 32 32 11 141 32 32 = 264 := by decide +kernel
private theorem hsB_z51 : Nat.sqrt 264 = 16 := by decide +kernel
private theorem hML_z51 : buildCMid 32 32 11 141 (nmin (109 + 1) 32) 0 = cML_z51 := by decide +kernel
private theorem hRL_z51 : buildRInf 11 264 200 1 = rIL_z51 := by decide +kernel
private theorem hPK_z51_0 : pluckerChunk 109 32 32 11 141 11 16 cML_z51 rIL_z51 264 40 133 0 0 = (414793, 6794622) := by decide +kernel
private theorem hPK_z51_1 : pluckerChunk 109 32 32 11 141 11 16 cML_z51 rIL_z51 264 40 93 414793 6794622 = (951153, 28718502) := by decide +kernel
private theorem hPK_z51_2 : pluckerChunk 109 32 32 11 141 11 16 cML_z51 rIL_z51 264 40 53 951153 28718502 = (1079237, 38305036) := by decide +kernel
private theorem hPK_z51_3 : pluckerChunk 109 32 32 11 141 11 16 cML_z51 rIL_z51 264 40 13 1079237 38305036 = (1079237, 38305036) := by decide +kernel
private theorem hPK_z51_4 : pluckerChunk 109 32 32 11 141 11 16 cML_z51 rIL_z51 264 13 0 1079237 38305036 = (1079237, 38305036) := by decide +kernel
private theorem hPK_z51 : pluckerUGFast 109 32 32 11 141 11 = (1079237, 38305036) := by
  apply pluckerUGFast_of_chunk hMF_z51 hsB_z51 hML_z51 hRL_z51
  rw [show 32 + 141 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_z51_0]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_z51_1]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_z51_2]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_z51_3]
  exact hPK_z51_4
private def cML_v51 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_v51 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255]
private theorem hMF_v51 : cFastB 32 32 11 141 32 32 = 264 := by decide +kernel
private theorem hsB_v51 : Nat.sqrt 264 = 16 := by decide +kernel
private theorem hML_v51 : buildCMid 32 32 11 141 (nmin (109 + 1) 32) 0 = cML_v51 := by decide +kernel
private theorem hRL_v51 : buildRInf 10 264 200 1 = rIL_v51 := by decide +kernel
private theorem hTS_v51 : triStatsFast 109 32 32 11 = (24816, 1544114, 492888) := by decide +kernel
private theorem hTR_v51_0 : triRankChunk 80 32 32 11 80 30 0 = 368517 := by decide +kernel
private theorem hTR_v51_1 : triRankChunk 80 32 32 11 30 0 368517 = 588122 := by decide +kernel
private theorem hTR_v51 : triRankFastB 80 109 32 32 11 = 588122 := by
  apply triRankFastB_of_chunk
  rw [show 109 + 1 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_v51_0]
  exact hTR_v51_1
private theorem hPK_v51_0 : pluckerChunk 109 32 32 11 141 10 16 cML_v51 rIL_v51 264 40 133 0 0 = (420140, 6449220) := by decide +kernel
private theorem hPK_v51_1 : pluckerChunk 109 32 32 11 141 10 16 cML_v51 rIL_v51 264 40 93 420140 6449220 = (968859, 28256716) := by decide +kernel
private theorem hPK_v51_2 : pluckerChunk 109 32 32 11 141 10 16 cML_v51 rIL_v51 264 40 53 968859 28256716 = (1106839, 38467804) := by decide +kernel
private theorem hPK_v51_3 : pluckerChunk 109 32 32 11 141 10 16 cML_v51 rIL_v51 264 40 13 1106839 38467804 = (1106839, 38467804) := by decide +kernel
private theorem hPK_v51_4 : pluckerChunk 109 32 32 11 141 10 16 cML_v51 rIL_v51 264 13 0 1106839 38467804 = (1106839, 38467804) := by decide +kernel
private theorem hPK_v51 : pluckerUGFast 109 32 32 11 141 10 = (1106839, 38467804) := by
  apply pluckerUGFast_of_chunk hMF_v51 hsB_v51 hML_v51 hRL_v51
  rw [show 32 + 141 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_v51_0]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_v51_1]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_v51_2]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_v51_3]
  exact hPK_v51_4

theorem entry51_2901 : proved 2901 3349 sheet51 := by
  change skewCheck 2901 3349 25000 11 ⟨80, 109, 32, 32, 11, 10, 142⟩ = true
  exact skewCheck_of_vals hTS_v51 hTR_v51 hPK_z51 hPK_v51 (by decide +kernel)

def sheet67 : Device := ⟨⟨60, 82, 24, 24, 9, 16, 166⟩, 187, 0⟩

private def cML_z67 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_z67 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156]
private theorem hMF_z67 : cFastB 24 24 9 106 24 24 = 160 := by decide +kernel
private theorem hsB_z67 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem hML_z67 : buildCMid 24 24 9 106 (nmin (82 + 1) 24) 0 = cML_z67 := by decide +kernel
private theorem hRL_z67 : buildRInf 0 160 200 1 = rIL_z67 := by decide +kernel
private theorem hPK_z67_0 : pluckerChunk 82 24 24 9 106 0 12 cML_z67 rIL_z67 160 40 90 0 0 = (259911, 1509018) := by decide +kernel
private theorem hPK_z67_1 : pluckerChunk 82 24 24 9 106 0 12 cML_z67 rIL_z67 160 40 50 259911 1509018 = (502267, 8671238) := by decide +kernel
private theorem hPK_z67_2 : pluckerChunk 82 24 24 9 106 0 12 cML_z67 rIL_z67 160 40 10 502267 8671238 = (530685, 10374846) := by decide +kernel
private theorem hPK_z67_3 : pluckerChunk 82 24 24 9 106 0 12 cML_z67 rIL_z67 160 10 0 530685 10374846 = (530685, 10374846) := by decide +kernel
private theorem hPK_z67 : pluckerUGFast 82 24 24 9 106 0 = (530685, 10374846) := by
  apply pluckerUGFast_of_chunk hMF_z67 hsB_z67 hML_z67 hRL_z67
  rw [show 24 + 106 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_z67_0]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_z67_1]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_z67_2]
  exact hPK_z67_3
private def cML_v67 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_v67 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem hMF_v67 : cFastB 24 24 9 106 24 24 = 160 := by decide +kernel
private theorem hsB_v67 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem hML_v67 : buildCMid 24 24 9 106 (nmin (82 + 1) 24) 0 = cML_v67 := by decide +kernel
private theorem hRL_v67 : buildRInf 16 160 200 1 = rIL_v67 := by decide +kernel
private theorem hTS_v67 : triStatsFast 82 24 24 9 = (11360, 531560, 171005) := by decide +kernel
private theorem hTR_v67_0 : triRankChunk 60 24 24 9 80 3 0 = 201189 := by decide +kernel
private theorem hTR_v67_1 : triRankChunk 60 24 24 9 3 0 201189 = 201774 := by decide +kernel
private theorem hTR_v67 : triRankFastB 60 82 24 24 9 = 201774 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_v67_0]
  exact hTR_v67_1
private theorem hPK_v67_0 : pluckerChunk 82 24 24 9 106 16 12 cML_v67 rIL_v67 160 40 90 0 0 = (188070, 4446705) := by decide +kernel
private theorem hPK_v67_1 : pluckerChunk 82 24 24 9 106 16 12 cML_v67 rIL_v67 160 40 50 188070 4446705 = (291151, 9380912) := by decide +kernel
private theorem hPK_v67_2 : pluckerChunk 82 24 24 9 106 16 12 cML_v67 rIL_v67 160 40 10 291151 9380912 = (291151, 9380912) := by decide +kernel
private theorem hPK_v67_3 : pluckerChunk 82 24 24 9 106 16 12 cML_v67 rIL_v67 160 10 0 291151 9380912 = (291151, 9380912) := by decide +kernel
private theorem hPK_v67 : pluckerUGFast 82 24 24 9 106 16 = (291151, 9380912) := by
  apply pluckerUGFast_of_chunk hMF_v67 hsB_v67 hML_v67 hRL_v67
  rw [show 24 + 106 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_v67_0]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_v67_1]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_v67_2]
  exact hPK_v67_3

theorem entry67_2901 : proved 2901 3349 sheet67 := by
  change skewCheck 2901 3349 187 0 ⟨60, 82, 24, 24, 9, 16, 166⟩ = true
  exact skewCheck_of_vals hTS_v67 hTR_v67 hPK_z67 hPK_v67 (by decide +kernel)

def sheet83 : Device := ⟨⟨50, 69, 19, 19, 6, 2, 101⟩, 25000, 6⟩

private def cML_z83 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 83, 88, 92, 95, 97]
private def rIL_z83 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem hMF_z83 : cFastB 19 19 6 88 19 19 = 98 := by decide +kernel
private theorem hsB_z83 : Nat.sqrt 98 = 9 := by decide +kernel
private theorem hML_z83 : buildCMid 19 19 6 88 (nmin (69 + 1) 19) 0 = cML_z83 := by decide +kernel
private theorem hRL_z83 : buildRInf 6 98 200 1 = rIL_z83 := by decide +kernel
private theorem hPK_z83_0 : pluckerChunk 69 19 19 6 88 6 9 cML_z83 rIL_z83 98 40 67 0 0 = (123200, 1886844) := by decide +kernel
private theorem hPK_z83_1 : pluckerChunk 69 19 19 6 88 6 9 cML_z83 rIL_z83 98 40 27 123200 1886844 = (170311, 3793114) := by decide +kernel
private theorem hPK_z83_2 : pluckerChunk 69 19 19 6 88 6 9 cML_z83 rIL_z83 98 27 0 170311 3793114 = (170311, 3793114) := by decide +kernel
private theorem hPK_z83 : pluckerUGFast 69 19 19 6 88 6 = (170311, 3793114) := by
  apply pluckerUGFast_of_chunk hMF_z83 hsB_z83 hML_z83 hRL_z83
  rw [show 19 + 88 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_z83_0]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_z83_1]
  exact hPK_z83_2
private def cML_v83 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 83, 88, 92, 95, 97]
private def rIL_v83 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91]
private theorem hMF_v83 : cFastB 19 19 6 88 19 19 = 98 := by decide +kernel
private theorem hsB_v83 : Nat.sqrt 98 = 9 := by decide +kernel
private theorem hML_v83 : buildCMid 19 19 6 88 (nmin (69 + 1) 19) 0 = cML_v83 := by decide +kernel
private theorem hRL_v83 : buildRInf 2 98 200 1 = rIL_v83 := by decide +kernel
private theorem hTS_v83 : triStatsFast 69 19 19 6 = (5929, 231721, 68740) := by decide +kernel
private theorem hTR_v83_0 : triRankChunk 50 19 19 6 70 0 0 = 87906 := by decide +kernel
private theorem hTR_v83 : triRankFastB 50 69 19 19 6 = 87906 := by
  apply triRankFastB_of_chunk
  exact hTR_v83_0
private theorem hPK_v83_0 : pluckerChunk 69 19 19 6 88 2 9 cML_v83 rIL_v83 98 40 67 0 0 = (137194, 1441769) := by decide +kernel
private theorem hPK_v83_1 : pluckerChunk 69 19 19 6 88 2 9 cML_v83 rIL_v83 98 40 27 137194 1441769 = (203964, 3872741) := by decide +kernel
private theorem hPK_v83_2 : pluckerChunk 69 19 19 6 88 2 9 cML_v83 rIL_v83 98 27 0 203964 3872741 = (203995, 3874803) := by decide +kernel
private theorem hPK_v83 : pluckerUGFast 69 19 19 6 88 2 = (203995, 3874803) := by
  apply pluckerUGFast_of_chunk hMF_v83 hsB_v83 hML_v83 hRL_v83
  rw [show 19 + 88 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_v83_0]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_v83_1]
  exact hPK_v83_2

theorem entry83_3201 : proved 3201 3349 sheet83 := by
  change skewCheck 3201 3349 25000 6 ⟨50, 69, 19, 19, 6, 2, 101⟩ = true
  exact skewCheck_of_vals hTS_v83 hTR_v83 hPK_z83 hPK_v83 (by decide +kernel)

def sheet99 : Device := ⟨⟨44, 60, 16, 16, 4, 1, 164⟩, 25000, 4⟩

private def cML_z99 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 59, 62, 64]
private def rIL_z99 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60]
private theorem hMF_z99 : cFastB 16 16 4 76 16 16 = 65 := by decide +kernel
private theorem hsB_z99 : Nat.sqrt 65 = 8 := by decide +kernel
private theorem hML_z99 : buildCMid 16 16 4 76 (nmin (60 + 1) 16) 0 = cML_z99 := by decide +kernel
private theorem hRL_z99 : buildRInf 4 65 200 1 = rIL_z99 := by decide +kernel
private theorem hPK_z99_0 : pluckerChunk 60 16 16 4 76 4 8 cML_z99 rIL_z99 65 40 52 0 0 = (74102, 1054690) := by decide +kernel
private theorem hPK_z99_1 : pluckerChunk 60 16 16 4 76 4 8 cML_z99 rIL_z99 65 40 12 74102 1054690 = (90877, 1701112) := by decide +kernel
private theorem hPK_z99_2 : pluckerChunk 60 16 16 4 76 4 8 cML_z99 rIL_z99 65 12 0 90877 1701112 = (90877, 1701112) := by decide +kernel
private theorem hPK_z99 : pluckerUGFast 60 16 16 4 76 4 = (90877, 1701112) := by
  apply pluckerUGFast_of_chunk hMF_z99 hsB_z99 hML_z99 hRL_z99
  rw [show 16 + 76 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z99_0]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z99_1]
  exact hPK_z99_2
private def cML_v99 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 59, 62, 64]
private def rIL_v99 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_v99 : cFastB 16 16 4 76 16 16 = 65 := by decide +kernel
private theorem hsB_v99 : Nat.sqrt 65 = 8 := by decide +kernel
private theorem hML_v99 : buildCMid 16 16 4 76 (nmin (60 + 1) 16) 0 = cML_v99 := by decide +kernel
private theorem hRL_v99 : buildRInf 1 65 200 1 = rIL_v99 := by decide +kernel
private theorem hTS_v99 : triStatsFast 60 16 16 4 = (3445, 116610, 32350) := by decide +kernel
private theorem hTR_v99_0 : triRankChunk 44 16 16 4 61 0 0 = 46100 := by decide +kernel
private theorem hTR_v99 : triRankFastB 44 60 16 16 4 = 46100 := by
  apply triRankFastB_of_chunk
  exact hTR_v99_0
private theorem hPK_v99_0 : pluckerChunk 60 16 16 4 76 1 8 cML_v99 rIL_v99 65 40 52 0 0 = (82400, 857397) := by decide +kernel
private theorem hPK_v99_1 : pluckerChunk 60 16 16 4 76 1 8 cML_v99 rIL_v99 65 40 12 82400 857397 = (107230, 1729941) := by decide +kernel
private theorem hPK_v99_2 : pluckerChunk 60 16 16 4 76 1 8 cML_v99 rIL_v99 65 12 0 107230 1729941 = (107230, 1729941) := by decide +kernel
private theorem hPK_v99 : pluckerUGFast 60 16 16 4 76 1 = (107230, 1729941) := by
  apply pluckerUGFast_of_chunk hMF_v99 hsB_v99 hML_v99 hRL_v99
  rw [show 16 + 76 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v99_0]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v99_1]
  exact hPK_v99_2

theorem entry99_3201 : proved 3201 3349 sheet99 := by
  change skewCheck 3201 3349 25000 4 ⟨44, 60, 16, 16, 4, 1, 164⟩ = true
  exact skewCheck_of_vals hTS_v99 hTR_v99 hPK_z99 hPK_v99 (by decide +kernel)

def sheet115 : Device := ⟨⟨33, 45, 13, 13, 5, 1, 83⟩, 85, 0⟩

private def cML_z115 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_z115 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_z115 : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem hsB_z115 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_z115 : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_z115 := by decide +kernel
private theorem hRL_z115 : buildRInf 0 54 200 1 = rIL_z115 := by decide +kernel
private theorem hPK_z115_0 : pluckerChunk 45 13 13 5 58 0 7 cML_z115 rIL_z115 54 40 31 0 0 = (49146, 437433) := by decide +kernel
private theorem hPK_z115_1 : pluckerChunk 45 13 13 5 58 0 7 cML_z115 rIL_z115 54 31 0 49146 437433 = (54628, 605457) := by decide +kernel
private theorem hPK_z115 : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk hMF_z115 hsB_z115 hML_z115 hRL_z115
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_z115_0]
  exact hPK_z115_1
private def cML_v115 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_v115 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_v115 : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem hsB_v115 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_v115 : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_v115 := by decide +kernel
private theorem hRL_v115 : buildRInf 1 54 200 1 = rIL_v115 := by decide +kernel
private theorem hTS_v115 : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel
private theorem hTR_v115_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
private theorem hTR_v115 : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact hTR_v115_0
private theorem hPK_v115_0 : pluckerChunk 45 13 13 5 58 1 7 cML_v115 rIL_v115 54 40 31 0 0 = (45878, 477841) := by decide +kernel
private theorem hPK_v115_1 : pluckerChunk 45 13 13 5 58 1 7 cML_v115 rIL_v115 54 31 0 45878 477841 = (49719, 601944) := by decide +kernel
private theorem hPK_v115 : pluckerUGFast 45 13 13 5 58 1 = (49719, 601944) := by
  apply pluckerUGFast_of_chunk hMF_v115 hsB_v115 hML_v115 hRL_v115
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_v115_0]
  exact hPK_v115_1

theorem entry115_3201 : proved 3201 3349 sheet115 := by
  change skewCheck 3201 3349 85 0 ⟨33, 45, 13, 13, 5, 1, 83⟩ = true
  exact skewCheck_of_vals hTS_v115 hTR_v115 hPK_z115 hPK_v115 (by decide +kernel)


end Koala7039.Projection.Cases
