import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
namespace Koala7039.Projection
open Koala7000.MiddleBanks
def device2 : Device := ⟨⟨187, 256, 77, 77, 29, 42, 214⟩, 25000000, 29⟩

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 825, 855, 885, 915, 945, 975, 1005, 1035, 1064, 1092, 1119, 1145, 1170, 1194, 1217, 1239, 1260, 1280, 1299, 1317, 1334, 1350, 1365, 1379, 1392, 1404, 1415, 1425, 1434, 1442, 1449, 1455, 1460, 1464, 1467, 1469]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811, 857, 904, 951, 999, 1047, 1096, 1145, 1195, 1245, 1296, 1347, 1399, 1451]
private theorem hMF_z2 : cFastB 77 77 29 333 77 77 = 1470 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 1470 = 38 := by decide +kernel
private theorem hML_z2 : buildCMid 77 77 29 333 (nmin (256 + 1) 77) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 29 1470 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 256 77 77 29 333 29 38 cML_z2 rIL_z2 1470 40 370 0 0 = (1246301, 41133566) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 256 77 77 29 333 29 38 cML_z2 rIL_z2 1470 40 330 1246301 41133566 = (8438577, 310466306) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 256 77 77 29 333 29 38 cML_z2 rIL_z2 1470 40 290 8438577 310466306 = (17666177, 875388117) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 256 77 77 29 333 29 38 cML_z2 rIL_z2 1470 40 250 17666177 875388117 = (24543057, 1570447097) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 256 77 77 29 333 29 38 cML_z2 rIL_z2 1470 40 210 24543057 1570447097 = (29067937, 2207664477) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 256 77 77 29 333 29 38 cML_z2 rIL_z2 1470 40 170 29067937 2207664477 = (31242602, 2599187564) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 256 77 77 29 333 29 38 cML_z2 rIL_z2 1470 40 130 31242602 2599187564 = (31539609, 2663382106) := by decide +kernel
private theorem hPK_z2_7 : pluckerChunk 256 77 77 29 333 29 38 cML_z2 rIL_z2 1470 40 90 31539609 2663382106 = (31539609, 2663382106) := by decide +kernel
private theorem hPK_z2_8 : pluckerChunk 256 77 77 29 333 29 38 cML_z2 rIL_z2 1470 40 50 31539609 2663382106 = (31539609, 2663382106) := by decide +kernel
private theorem hPK_z2_9 : pluckerChunk 256 77 77 29 333 29 38 cML_z2 rIL_z2 1470 40 10 31539609 2663382106 = (31539609, 2663382106) := by decide +kernel
private theorem hPK_z2_10 : pluckerChunk 256 77 77 29 333 29 38 cML_z2 rIL_z2 1470 10 0 31539609 2663382106 = (31539609, 2663382106) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 256 77 77 29 333 29 = (31539609, 2663382106) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 77 + 333 = 40 + 370 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 370 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_6]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_7]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_8]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_9]
  exact hPK_z2_10
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 825, 855, 885, 915, 945, 975, 1005, 1035, 1064, 1092, 1119, 1145, 1170, 1194, 1217, 1239, 1260, 1280, 1299, 1317, 1334, 1350, 1365, 1379, 1392, 1404, 1415, 1425, 1434, 1442, 1449, 1455, 1460, 1464, 1467, 1469]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200, 1261, 1323, 1387, 1451]
private theorem hMF_v2 : cFastB 77 77 29 333 77 77 = 1470 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 1470 = 38 := by decide +kernel
private theorem hML_v2 : buildCMid 77 77 29 333 (nmin (256 + 1) 77) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 42 1470 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 256 77 77 29 = (321195, 47093900, 15637050) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 187 77 77 29 80 177 0 = 759259 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 187 77 77 29 80 97 759259 = 6980630 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 187 77 77 29 80 17 6980630 = 17311020 := by decide +kernel
private theorem hTR_v2_3 : triRankChunk 187 77 77 29 17 0 17311020 = 17480595 := by decide +kernel
private theorem hTR_v2 : triRankFastB 187 256 77 77 29 = 17480595 := by
  apply triRankFastB_of_chunk
  rw [show 256 + 1 = 80 + 177 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 177 = 80 + 97 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  rw [show 97 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_2]
  exact hTR_v2_3
private theorem hPK_v2_0 : pluckerChunk 256 77 77 29 333 42 38 cML_v2 rIL_v2 1470 40 370 0 0 = (1168951, 53779472) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 256 77 77 29 333 42 38 cML_v2 rIL_v2 1470 40 330 1168951 53779472 = (7863822, 391683330) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 256 77 77 29 333 42 38 cML_v2 rIL_v2 1470 40 290 7863822 391683330 = (16302440, 1021490699) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 256 77 77 29 333 42 38 cML_v2 rIL_v2 1470 40 250 16302440 1021490699 = (22388960, 1718399399) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 256 77 77 29 333 42 38 cML_v2 rIL_v2 1470 40 210 22388960 1718399399 = (26123480, 2294237699) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 256 77 77 29 333 42 38 cML_v2 rIL_v2 1470 40 170 26123480 2294237699 = (27534561, 2566440627) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 256 77 77 29 333 42 38 cML_v2 rIL_v2 1470 40 130 27534561 2566440627 = (27595050, 2580323028) := by decide +kernel
private theorem hPK_v2_7 : pluckerChunk 256 77 77 29 333 42 38 cML_v2 rIL_v2 1470 40 90 27595050 2580323028 = (27595050, 2580323028) := by decide +kernel
private theorem hPK_v2_8 : pluckerChunk 256 77 77 29 333 42 38 cML_v2 rIL_v2 1470 40 50 27595050 2580323028 = (27595050, 2580323028) := by decide +kernel
private theorem hPK_v2_9 : pluckerChunk 256 77 77 29 333 42 38 cML_v2 rIL_v2 1470 40 10 27595050 2580323028 = (27595050, 2580323028) := by decide +kernel
private theorem hPK_v2_10 : pluckerChunk 256 77 77 29 333 42 38 cML_v2 rIL_v2 1470 10 0 27595050 2580323028 = (27595050, 2580323028) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 256 77 77 29 333 42 = (27595050, 2580323028) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 77 + 333 = 40 + 370 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 370 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_6]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_7]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_8]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_9]
  exact hPK_v2_10

theorem checked2_2901 : proved 2901 3349 device2 := by
  change skewCheck 2901 3349 25000000 29 ⟨187, 256, 77, 77, 29, 42, 214⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

def device7 : Device := ⟨⟨123, 168, 50, 50, 19, 23, 167⟩, 8500000, 19⟩

private def cML_z7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 469, 487, 504, 520, 535, 549, 562, 574, 585, 595, 604, 612, 619, 625, 630, 634, 637, 639]
private def rIL_z7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620]
private theorem hMF_z7 : cFastB 50 50 19 218 50 50 = 640 := by decide +kernel
private theorem hsB_z7 : Nat.sqrt 640 = 25 := by decide +kernel
private theorem hML_z7 : buildCMid 50 50 19 218 (nmin (168 + 1) 50) 0 = cML_z7 := by decide +kernel
private theorem hRL_z7 : buildRInf 19 640 200 1 = rIL_z7 := by decide +kernel
private theorem hPK_z7_0 : pluckerChunk 168 50 50 19 218 19 25 cML_z7 rIL_z7 640 40 228 0 0 = (782201, 18008814) := by decide +kernel
private theorem hPK_z7_1 : pluckerChunk 168 50 50 19 218 19 25 cML_z7 rIL_z7 640 40 188 782201 18008814 = (3418426, 113654229) := by decide +kernel
private theorem hPK_z7_2 : pluckerChunk 168 50 50 19 218 19 25 cML_z7 rIL_z7 640 40 148 3418426 113654229 = (5178626, 243533029) := by decide +kernel
private theorem hPK_z7_3 : pluckerChunk 168 50 50 19 218 19 25 cML_z7 rIL_z7 640 40 108 5178626 243533029 = (5915741, 325922399) := by decide +kernel
private theorem hPK_z7_4 : pluckerChunk 168 50 50 19 218 19 25 cML_z7 rIL_z7 640 40 68 5915741 325922399 = (5955931, 331733678) := by decide +kernel
private theorem hPK_z7_5 : pluckerChunk 168 50 50 19 218 19 25 cML_z7 rIL_z7 640 40 28 5955931 331733678 = (5955931, 331733678) := by decide +kernel
private theorem hPK_z7_6 : pluckerChunk 168 50 50 19 218 19 25 cML_z7 rIL_z7 640 28 0 5955931 331733678 = (5955931, 331733678) := by decide +kernel
private theorem hPK_z7 : pluckerUGFast 168 50 50 19 218 19 = (5955931, 331733678) := by
  apply pluckerUGFast_of_chunk hMF_z7 hsB_z7 hML_z7 hRL_z7
  rw [show 50 + 218 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_0]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_1]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_2]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_3]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_4]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_5]
  exact hPK_z7_6
private def cML_v7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 469, 487, 504, 520, 535, 549, 562, 574, 585, 595, 604, 612, 619, 625, 630, 634, 637, 639]
private def rIL_v7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616]
private theorem hMF_v7 : cFastB 50 50 19 218 50 50 = 640 := by decide +kernel
private theorem hsB_v7 : Nat.sqrt 640 = 25 := by decide +kernel
private theorem hML_v7 : buildCMid 50 50 19 218 (nmin (168 + 1) 50) 0 = cML_v7 := by decide +kernel
private theorem hRL_v7 : buildRInf 23 640 200 1 = rIL_v7 := by decide +kernel
private theorem hTS_v7 : triStatsFast 168 50 50 19 = (92160, 8855520, 2912160) := by decide +kernel
private theorem hTR_v7_0 : triRankChunk 123 50 50 19 80 89 0 = 560444 := by decide +kernel
private theorem hTR_v7_1 : triRankChunk 123 50 50 19 80 9 560444 = 3304174 := by decide +kernel
private theorem hTR_v7_2 : triRankChunk 123 50 50 19 9 0 3304174 = 3323479 := by decide +kernel
private theorem hTR_v7 : triRankFastB 123 168 50 50 19 = 3323479 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_0]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_1]
  exact hTR_v7_2
private theorem hPK_v7_0 : pluckerChunk 168 50 50 19 218 23 25 cML_v7 rIL_v7 640 40 228 0 0 = (758401, 20495662) := by decide +kernel
private theorem hPK_v7_1 : pluckerChunk 168 50 50 19 218 23 25 cML_v7 rIL_v7 640 40 188 758401 20495662 = (3292641, 122910341) := by decide +kernel
private theorem hPK_v7_2 : pluckerChunk 168 50 50 19 218 23 25 cML_v7 rIL_v7 640 40 148 3292641 122910341 = (4944441, 251674541) := by decide +kernel
private theorem hPK_v7_3 : pluckerChunk 168 50 50 19 218 23 25 cML_v7 rIL_v7 640 40 108 4944441 251674541 = (5575405, 324566532) := by decide +kernel
private theorem hPK_v7_4 : pluckerChunk 168 50 50 19 218 23 25 cML_v7 rIL_v7 640 40 68 5575405 324566532 = (5594221, 327367067) := by decide +kernel
private theorem hPK_v7_5 : pluckerChunk 168 50 50 19 218 23 25 cML_v7 rIL_v7 640 40 28 5594221 327367067 = (5594221, 327367067) := by decide +kernel
private theorem hPK_v7_6 : pluckerChunk 168 50 50 19 218 23 25 cML_v7 rIL_v7 640 28 0 5594221 327367067 = (5594221, 327367067) := by decide +kernel
private theorem hPK_v7 : pluckerUGFast 168 50 50 19 218 23 = (5594221, 327367067) := by
  apply pluckerUGFast_of_chunk hMF_v7 hsB_v7 hML_v7 hRL_v7
  rw [show 50 + 218 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_0]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_1]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_2]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_3]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_4]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_5]
  exact hPK_v7_6

theorem checked7_2901 : proved 2901 3349 device7 := by
  change skewCheck 2901 3349 8500000 19 ⟨123, 168, 50, 50, 19, 23, 167⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)


theorem checked7_3001 : proved 3001 3349 device7 := by
  change skewCheck 3001 3349 8500000 19 ⟨123, 168, 50, 50, 19, 23, 167⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)

def device12 : Device := ⟨⟨89, 122, 35, 35, 13, 10, 120⟩, 8500000, 13⟩

private def cML_z12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 244, 256, 267, 277, 286, 294, 301, 307, 312, 316, 319, 321]
private def rIL_z12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303]
private theorem hMF_z12 : cFastB 35 35 13 157 35 35 = 322 := by decide +kernel
private theorem hsB_z12 : Nat.sqrt 322 = 17 := by decide +kernel
private theorem hML_z12 : buildCMid 35 35 13 157 (nmin (122 + 1) 35) 0 = cML_z12 := by decide +kernel
private theorem hRL_z12 : buildRInf 13 322 200 1 = rIL_z12 := by decide +kernel
private theorem hPK_z12_0 : pluckerChunk 122 35 35 13 157 13 17 cML_z12 rIL_z12 322 40 152 0 0 = (512102, 9039970) := by decide +kernel
private theorem hPK_z12_1 : pluckerChunk 122 35 35 13 157 13 17 cML_z12 rIL_z12 322 40 112 512102 9039970 = (1324057, 42016482) := by decide +kernel
private theorem hPK_z12_2 : pluckerChunk 122 35 35 13 157 13 17 cML_z12 rIL_z12 322 40 72 1324057 42016482 = (1621732, 65073633) := by decide +kernel
private theorem hPK_z12_3 : pluckerChunk 122 35 35 13 157 13 17 cML_z12 rIL_z12 322 40 32 1621732 65073633 = (1626536, 65597174) := by decide +kernel
private theorem hPK_z12_4 : pluckerChunk 122 35 35 13 157 13 17 cML_z12 rIL_z12 322 32 0 1626536 65597174 = (1626536, 65597174) := by decide +kernel
private theorem hPK_z12 : pluckerUGFast 122 35 35 13 157 13 = (1626536, 65597174) := by
  apply pluckerUGFast_of_chunk hMF_z12 hsB_z12 hML_z12 hRL_z12
  rw [show 35 + 157 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_z12_0]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_z12_1]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_z12_2]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_z12_3]
  exact hPK_z12_4
private def cML_v12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 244, 256, 267, 277, 286, 294, 301, 307, 312, 316, 319, 321]
private def rIL_v12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319]
private theorem hMF_v12 : cFastB 35 35 13 157 35 35 = 322 := by decide +kernel
private theorem hsB_v12 : Nat.sqrt 322 = 17 := by decide +kernel
private theorem hML_v12 : buildCMid 35 35 13 157 (nmin (122 + 1) 35) 0 = cML_v12 := by decide +kernel
private theorem hRL_v12 : buildRInf 10 322 200 1 = rIL_v12 := by decide +kernel
private theorem hTS_v12 : triStatsFast 122 35 35 13 = (33971, 2359777, 747901) := by decide +kernel
private theorem hTR_v12_0 : triRankChunk 89 35 35 13 80 43 0 = 394162 := by decide +kernel
private theorem hTR_v12_1 : triRankChunk 89 35 35 13 43 0 394162 = 890364 := by decide +kernel
private theorem hTR_v12 : triRankFastB 89 122 35 35 13 = 890364 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 80 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_v12_0]
  exact hTR_v12_1
private theorem hPK_v12_0 : pluckerChunk 122 35 35 13 157 10 17 cML_v12 rIL_v12 322 40 152 0 0 = (529168, 7731730) := by decide +kernel
private theorem hPK_v12_1 : pluckerChunk 122 35 35 13 157 10 17 cML_v12 rIL_v12 322 40 112 529168 7731730 = (1386187, 39597205) := by decide +kernel
private theorem hPK_v12_2 : pluckerChunk 122 35 35 13 157 10 17 cML_v12 rIL_v12 322 40 72 1386187 39597205 = (1728403, 65087244) := by decide +kernel
private theorem hPK_v12_3 : pluckerChunk 122 35 35 13 157 10 17 cML_v12 rIL_v12 322 40 32 1728403 65087244 = (1740046, 66314334) := by decide +kernel
private theorem hPK_v12_4 : pluckerChunk 122 35 35 13 157 10 17 cML_v12 rIL_v12 322 32 0 1740046 66314334 = (1740046, 66314334) := by decide +kernel
private theorem hPK_v12 : pluckerUGFast 122 35 35 13 157 10 = (1740046, 66314334) := by
  apply pluckerUGFast_of_chunk hMF_v12 hsB_v12 hML_v12 hRL_v12
  rw [show 35 + 157 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_v12_0]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_v12_1]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_v12_2]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_v12_3]
  exact hPK_v12_4

theorem checked12_2901 : proved 2901 3349 device12 := by
  change skewCheck 2901 3349 8500000 13 ⟨89, 122, 35, 35, 13, 10, 120⟩ = true
  exact skewCheck_of_vals hTS_v12 hTR_v12 hPK_z12 hPK_v12 (by decide +kernel)


theorem checked12_3001 : proved 3001 3349 device12 := by
  change skewCheck 3001 3349 8500000 13 ⟨89, 122, 35, 35, 13, 10, 120⟩ = true
  exact skewCheck_of_vals hTS_v12 hTR_v12 hPK_z12 hPK_v12 (by decide +kernel)

def device17 : Device := ⟨⟨51, 69, 22, 22, 10, 4, 78⟩, 78, 0⟩

private def cML_z17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 98, 107, 115, 122, 128, 133, 137, 140, 142]
private def rIL_z17 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132]
private theorem hMF_z17 : cFastB 22 22 10 91 22 22 = 143 := by decide +kernel
private theorem hsB_z17 : Nat.sqrt 143 = 11 := by decide +kernel
private theorem hML_z17 : buildCMid 22 22 10 91 (nmin (69 + 1) 22) 0 = cML_z17 := by decide +kernel
private theorem hRL_z17 : buildRInf 0 143 200 1 = rIL_z17 := by decide +kernel
private theorem hPK_z17_0 : pluckerChunk 69 22 22 10 91 0 11 cML_z17 rIL_z17 143 40 73 0 0 = (195349, 1196402) := by decide +kernel
private theorem hPK_z17_1 : pluckerChunk 69 22 22 10 91 0 11 cML_z17 rIL_z17 143 40 33 195349 1196402 = (332818, 5237259) := by decide +kernel
private theorem hPK_z17_2 : pluckerChunk 69 22 22 10 91 0 11 cML_z17 rIL_z17 143 33 0 332818 5237259 = (335764, 5407763) := by decide +kernel
private theorem hPK_z17 : pluckerUGFast 69 22 22 10 91 0 = (335764, 5407763) := by
  apply pluckerUGFast_of_chunk hMF_z17 hsB_z17 hML_z17 hRL_z17
  rw [show 22 + 91 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_z17_0]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_z17_1]
  exact hPK_z17_2
private def cML_v17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 98, 107, 115, 122, 128, 133, 137, 140, 142]
private def rIL_v17 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139]
private theorem hMF_v17 : cFastB 22 22 10 91 22 22 = 143 := by decide +kernel
private theorem hsB_v17 : Nat.sqrt 143 = 11 := by decide +kernel
private theorem hML_v17 : buildCMid 22 22 10 91 (nmin (69 + 1) 22) 0 = cML_v17 := by decide +kernel
private theorem hRL_v17 : buildRInf 4 143 200 1 = rIL_v17 := by decide +kernel
private theorem hTS_v17 : triStatsFast 69 22 22 10 = (8437, 335764, 118580) := by decide +kernel
private theorem hTR_v17_0 : triRankChunk 51 22 22 10 70 0 0 = 127480 := by decide +kernel
private theorem hTR_v17 : triRankFastB 51 69 22 22 10 = 127480 := by
  apply triRankFastB_of_chunk
  exact hTR_v17_0
private theorem hPK_v17_0 : pluckerChunk 69 22 22 10 91 4 11 cML_v17 rIL_v17 143 40 73 0 0 = (174227, 2011924) := by decide +kernel
private theorem hPK_v17_1 : pluckerChunk 69 22 22 10 91 4 11 cML_v17 rIL_v17 143 40 33 174227 2011924 = (266516, 5306092) := by decide +kernel
private theorem hPK_v17_2 : pluckerChunk 69 22 22 10 91 4 11 cML_v17 rIL_v17 143 33 0 266516 5306092 = (266541, 5307761) := by decide +kernel
private theorem hPK_v17 : pluckerUGFast 69 22 22 10 91 4 = (266541, 5307761) := by
  apply pluckerUGFast_of_chunk hMF_v17 hsB_v17 hML_v17 hRL_v17
  rw [show 22 + 91 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_v17_0]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_v17_1]
  exact hPK_v17_2

theorem checked17_2901 : proved 2901 3349 device17 := by
  change skewCheck 2901 3349 78 0 ⟨51, 69, 22, 22, 10, 4, 78⟩ = true
  exact skewCheck_of_vals hTS_v17 hTR_v17 hPK_z17 hPK_v17 (by decide +kernel)


theorem checked17_3001 : proved 3001 3349 device17 := by
  change skewCheck 3001 3349 78 0 ⟨51, 69, 22, 22, 10, 4, 78⟩ = true
  exact skewCheck_of_vals hTS_v17 hTR_v17 hPK_z17 hPK_v17 (by decide +kernel)


end Koala7039.Projection
