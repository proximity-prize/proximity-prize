import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

def win3 : WindowCert :=
  { lo := 2101, hi := 2400
    ones := ![
    ⟨98, 133, 42, 41, 18, 0, 49050⟩,
    ⟨107, 145, 46, 45, 20, 1, 233471⟩,
    ⟨119, 162, 51, 51, 22, 2, 3263⟩,
    ⟨133, 181, 56, 54, 23, 3, 4216⟩,
    ⟨135, 184, 57, 56, 24, 4, 94697⟩,
    ⟨140, 191, 60, 59, 26, 5, 753219⟩,
    ⟨149, 202, 64, 63, 27, 6, 449903⟩,
    ⟨152, 207, 67, 67, 30, 7, 168641⟩,
    ⟨190, 259, 82, 82, 35, 12, 41043⟩
    ]
    h0 := ⟨45, 61, 19, 19, 8, 1, 77⟩
    h1 := ⟨122, 166, 53, 52, 24, 16, 152⟩ }

-- Window 3, o0
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 322, 339, 355, 370, 384, 397, 409, 420, 430, 439, 447, 454, 460, 465, 469, 472]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462]
private theorem hMF_o0 : cFastB 42 41 18 175 41 42 = 474 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 474 = 21 := by decide +kernel
private theorem hML_o0 : buildCMid 42 41 18 175 (nmin (133 + 1) 41) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 474 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 133 42 41 18 = (53583, 4105450, 1438616) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 98 42 41 18 80 54 0 = 564302 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 98 42 41 18 54 0 564302 = 1539346 := by decide +kernel
private theorem hTR_o0 : triRankFastB 98 133 42 41 18 = 1539346 := by
  apply triRankFastB_of_chunk
  rw [show 133 + 1 = 80 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 40 177 0 0 = (686657, 2768731) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 40 137 686657 2768731 = (2522558, 30961701) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 40 97 2522558 30961701 = (3679913, 88390227) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 40 57 3679913 88390227 = (4091613, 123731411) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 40 17 4091613 123731411 = (4104029, 125173759) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 17 0 4104029 125173759 = (4104029, 125173759) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 133 42 41 18 175 0 = (4104029, 125173759) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 42 + 175 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win3.lo win3.hi 1 (win3.ones 0) = true := by
  change rowCheck 2101 2400 1 ⟨98, 133, 42, 41, 18, 0, 49050⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Window 3, o1
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549]
private theorem hMF_o1 : cFastB 46 45 20 191 45 46 = 566 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 566 = 23 := by decide +kernel
private theorem hML_o1 : buildCMid 46 45 20 191 (nmin (145 + 1) 45) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 566 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 145 46 45 20 = (69641, 5821100, 2052245) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 107 46 45 20 80 66 0 = 622437 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 107 46 45 20 66 0 622437 = 2185025 := by decide +kernel
private theorem hTR_o1 : triRankFastB 107 145 46 45 20 = 2185025 := by
  apply triRankFastB_of_chunk
  rw [show 145 + 1 = 80 + 66 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 145 46 45 20 191 1 23 cML_o1 rIL_o1 566 40 197 0 0 = (752451, 3781251) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 145 46 45 20 191 1 23 cML_o1 rIL_o1 566 40 157 752451 3781251 = (3146797, 39722931) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 145 46 45 20 191 1 23 cML_o1 rIL_o1 566 40 117 3146797 39722931 = (4798676, 119142519) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 145 46 45 20 191 1 23 cML_o1 rIL_o1 566 40 77 4798676 119142519 = (5547432, 183313577) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 145 46 45 20 191 1 23 cML_o1 rIL_o1 566 40 37 5547432 183313577 = (5627365, 192668769) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 145 46 45 20 191 1 23 cML_o1 rIL_o1 566 37 0 5627365 192668769 = (5627365, 192668769) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 145 46 45 20 191 1 = (5627365, 192668769) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 46 + 191 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win3.lo win3.hi 1 (win3.ones 1) = true := by
  change rowCheck 2101 2400 1 ⟨107, 145, 46, 45, 20, 1, 233471⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Window 3, o2
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 459, 480, 500, 519, 537, 554, 570, 585, 599, 612, 624, 635, 645, 654, 662, 669, 675, 680, 684, 687, 689]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667]
private theorem hMF_o2 : cFastB 51 51 22 213 51 51 = 690 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 690 = 26 := by decide +kernel
private theorem hML_o2 : buildCMid 51 51 22 213 (nmin (162 + 1) 51) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 690 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 162 51 51 22 = (94875, 8853505, 3102585) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 119 51 51 22 80 83 0 = 659979 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 119 51 51 22 80 3 659979 = 3289629 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 119 51 51 22 3 0 3289629 = 3290804 := by decide +kernel
private theorem hTR_o2 : triRankFastB 119 162 51 51 22 = 3290804 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 162 51 51 22 213 2 26 cML_o2 rIL_o2 690 40 224 0 0 = (847651, 5102326) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 162 51 51 22 213 2 26 cML_o2 rIL_o2 690 40 184 847651 5102326 = (4068986, 51709693) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 162 51 51 22 213 2 26 cML_o2 rIL_o2 690 40 144 4068986 51709693 = (6569266, 165059941) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 162 51 51 22 213 2 26 cML_o2 rIL_o2 690 40 104 6569266 165059941 = (7967626, 282453441) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 162 51 51 22 213 2 26 cML_o2 rIL_o2 690 40 64 7967626 282453441 = (8339735, 326680391) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 162 51 51 22 213 2 26 cML_o2 rIL_o2 690 40 24 8339735 326680391 = (8341789, 326991994) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 162 51 51 22 213 2 26 cML_o2 rIL_o2 690 24 0 8341789 326991994 = (8341789, 326991994) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 162 51 51 22 213 2 = (8341789, 326991994) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 51 + 213 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win3.lo win3.hi 1 (win3.ones 2) = true := by
  change rowCheck 2101 2400 1 ⟨119, 162, 51, 51, 22, 2, 3263⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Window 3, o3
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 563, 585, 606, 626, 645, 663, 680, 696, 711, 725, 738, 750, 761, 771, 780, 788, 795, 801, 806, 810]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794]
private theorem hMF_o3 : cFastB 56 54 23 237 54 56 = 813 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 813 = 28 := by decide +kernel
private theorem hML_o3 : buildCMid 56 54 23 237 (nmin (181 + 1) 54) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 813 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 181 56 54 23 = (125284, 13028165, 4470735) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 133 56 54 23 80 102 0 = 679814 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 133 56 54 23 80 22 679814 = 4636730 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 133 56 54 23 22 0 4636730 = 4874044 := by decide +kernel
private theorem hTR_o3 : triRankFastB 133 181 56 54 23 = 4874044 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 181 56 54 23 237 3 28 cML_o3 rIL_o3 813 40 253 0 0 = (954751, 6696779) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 181 56 54 23 237 3 28 cML_o3 rIL_o3 813 40 213 954751 6696779 = (5088372, 65939787) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 181 56 54 23 237 3 28 cML_o3 rIL_o3 813 40 173 5088372 65939787 = (8663539, 219444106) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 181 56 54 23 237 3 28 cML_o3 rIL_o3 813 40 133 8663539 219444106 = (10945399, 406262446) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 181 56 54 23 237 3 28 cML_o3 rIL_o3 813 40 93 10945399 406262446 = (11936255, 524535029) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 181 56 54 23 237 3 28 cML_o3 rIL_o3 813 40 53 11936255 524535029 = (12035270, 539528897) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 181 56 54 23 237 3 28 cML_o3 rIL_o3 813 40 13 12035270 539528897 = (12035270, 539528897) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 181 56 54 23 237 3 28 cML_o3 rIL_o3 813 13 0 12035270 539528897 = (12035270, 539528897) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 181 56 54 23 237 3 = (12035270, 539528897) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 56 + 237 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win3.lo win3.hi 1 (win3.ones 3) = true := by
  change rowCheck 2101 2400 1 ⟨133, 181, 56, 54, 23, 3, 4216⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Window 3, o4
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 550, 574, 597, 619, 640, 660, 679, 697, 714, 730, 745, 759, 772, 784, 795, 805, 814, 822, 829, 835, 840, 844, 847]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840]
private theorem hMF_o4 : cFastB 57 56 24 241 56 57 = 849 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 849 = 29 := by decide +kernel
private theorem hML_o4 : buildCMid 57 56 24 241 (nmin (184 + 1) 56) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 849 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 184 57 56 24 = (132897, 14055476, 4847304) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 135 57 56 24 80 105 0 = 692669 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 135 57 56 24 80 25 692669 = 4890390 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 135 57 56 24 25 0 4890390 = 5232615 := by decide +kernel
private theorem hTR_o4 : triRankFastB 135 184 57 56 24 = 5232615 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 184 57 56 24 241 4 29 cML_o4 rIL_o4 849 40 258 0 0 = (966651, 7746408) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 184 57 56 24 241 4 29 cML_o4 rIL_o4 849 40 218 966651 7746408 = (5275753, 73318511) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 184 57 56 24 241 4 29 cML_o4 rIL_o4 849 40 178 5275753 73318511 = (9060501, 239467312) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 184 57 56 24 241 4 29 cML_o4 rIL_o4 849 40 138 9060501 239467312 = (11494481, 441202872) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 184 57 56 24 241 4 29 cML_o4 rIL_o4 849 40 98 11494481 441202872 = (12577681, 571775217) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 184 57 56 24 241 4 29 cML_o4 rIL_o4 849 40 58 12577681 571775217 = (12697556, 590102709) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 184 57 56 24 241 4 29 cML_o4 rIL_o4 849 40 18 12697556 590102709 = (12697556, 590102709) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 184 57 56 24 241 4 29 cML_o4 rIL_o4 849 18 0 12697556 590102709 = (12697556, 590102709) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 184 57 56 24 241 4 = (12697556, 590102709) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 57 + 241 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win3.lo win3.hi 1 (win3.ones 4) = true := by
  change rowCheck 2101 2400 1 ⟨135, 184, 57, 56, 24, 4, 94697⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Window 3, o5
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939, 942]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916]
private theorem hMF_o5 : cFastB 60 59 26 251 59 60 = 944 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 944 = 30 := by decide +kernel
private theorem hML_o5 : buildCMid 60 59 26 251 (nmin (191 + 1) 59) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 944 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 191 60 59 26 = (152958, 16823019, 5890518) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 140 60 59 26 80 112 0 = 742682 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 140 60 59 26 80 32 742682 = 5524847 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 140 60 59 26 32 0 5524847 = 6219629 := by decide +kernel
private theorem hTR_o5 : triRankFastB 140 191 60 59 26 = 6219629 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 191 60 59 26 251 5 30 cML_o5 rIL_o5 944 40 271 0 0 = (1002351, 9033393) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 191 60 59 26 251 5 30 cML_o5 rIL_o5 944 40 231 1002351 9033393 = (5791891, 83396652) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 191 60 59 26 251 5 30 cML_o5 rIL_o5 944 40 191 5791891 83396652 = (10253119, 274420192) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 191 60 59 26 251 5 30 cML_o5 rIL_o5 944 40 151 10253119 274420192 = (13217279, 516724592) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 191 60 59 26 251 5 30 cML_o5 rIL_o5 944 40 111 13217279 516724592 = (14673230, 691324830) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 191 60 59 26 251 5 30 cML_o5 rIL_o5 944 40 71 14673230 691324830 = (14915499, 728499152) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 191 60 59 26 251 5 30 cML_o5 rIL_o5 944 40 31 14915499 728499152 = (14915499, 728499152) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 191 60 59 26 251 5 30 cML_o5 rIL_o5 944 31 0 14915499 728499152 = (14915499, 728499152) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 191 60 59 26 251 5 = (14915499, 728499152) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 60 + 251 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win3.lo win3.hi 1 (win3.ones 5) = true := by
  change rowCheck 2101 2400 1 ⟨140, 191, 60, 59, 26, 5, 753219⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Window 3, o6
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 713, 739, 764, 788, 811, 833, 854, 874, 893, 911, 928, 944, 959, 973, 986, 998, 1009, 1019, 1028, 1036, 1043, 1049, 1054, 1058, 1061]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059]
private theorem hMF_o6 : cFastB 64 63 27 266 63 64 = 1063 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1063 = 32 := by decide +kernel
private theorem hML_o6 : buildCMid 64 63 27 266 (nmin (202 + 1) 63) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1063 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 202 64 63 27 = (181805, 21170275, 7447350) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 149 64 63 27 80 123 0 = 820704 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 149 64 63 27 80 43 820704 = 6332474 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 149 64 63 27 43 0 6332474 = 7920879 := by decide +kernel
private theorem hTR_o6 : triRankFastB 149 202 64 63 27 = 7920879 := by
  apply triRankFastB_of_chunk
  rw [show 202 + 1 = 80 + 123 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 123 = 80 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 202 64 63 27 266 6 32 cML_o6 rIL_o6 1063 40 290 0 0 = (1061851, 10629134) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 202 64 63 27 266 6 32 cML_o6 rIL_o6 1063 40 250 1061851 10629134 = (6497715, 96424187) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 202 64 63 27 266 6 32 cML_o6 rIL_o6 1063 40 210 6497715 96424187 = (11988104, 321699396) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 202 64 63 27 266 6 32 cML_o6 rIL_o6 1063 40 170 11988104 321699396 = (15804604, 626056036) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 202 64 63 27 266 6 32 cML_o6 rIL_o6 1063 40 130 15804604 626056036 = (17920320, 876814932) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 202 64 63 27 266 6 32 cML_o6 rIL_o6 1063 40 90 17920320 876814932 = (18487209, 964214482) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 202 64 63 27 266 6 32 cML_o6 rIL_o6 1063 40 50 18487209 964214482 = (18492744, 965256616) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 202 64 63 27 266 6 32 cML_o6 rIL_o6 1063 40 10 18492744 965256616 = (18492744, 965256616) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 202 64 63 27 266 6 32 cML_o6 rIL_o6 1063 10 0 18492744 965256616 = (18492744, 965256616) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 202 64 63 27 266 6 = (18492744, 965256616) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 64 + 266 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win3.lo win3.hi 1 (win3.ones 6) = true := by
  change rowCheck 2101 2400 1 ⟨149, 202, 64, 63, 27, 6, 449903⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Window 3, o7
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 743, 772, 800, 827, 853, 878, 902, 925, 947, 968, 988, 1007, 1025, 1042, 1058, 1073, 1087, 1100, 1112, 1123, 1133, 1142, 1150, 1157, 1163, 1168, 1172, 1175, 1177]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176]
private theorem hMF_o7 : cFastB 67 67 30 274 67 67 = 1178 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1178 = 34 := by decide +kernel
private theorem hML_o7 : buildCMid 67 67 30 274 (nmin (207 + 1) 67) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1178 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 207 67 67 30 = (205561, 24600763, 8868294) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 152 67 67 30 80 128 0 = 882395 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 152 67 67 30 80 48 882395 = 6882489 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 152 67 67 30 48 0 6882489 = 9041573 := by decide +kernel
private theorem hTR_o7 : triRankFastB 152 207 67 67 30 = 9041573 := by
  apply triRankFastB_of_chunk
  rw [show 207 + 1 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 207 67 67 30 274 7 34 cML_o7 rIL_o7 1178 40 301 0 0 = (1085651, 11952141) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 207 67 67 30 274 7 34 cML_o7 rIL_o7 1178 40 261 1085651 11952141 = (6931775, 106511263) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 207 67 67 30 274 7 34 cML_o7 rIL_o7 1178 40 221 6931775 106511263 = (13244092, 357487544) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 207 67 67 30 274 7 34 cML_o7 rIL_o7 1178 40 181 13244092 357487544 = (17713812, 707050804) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 207 67 67 30 274 7 34 cML_o7 rIL_o7 1178 40 141 17713812 707050804 = (20298732, 1009902064) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 207 67 67 30 274 7 34 cML_o7 rIL_o7 1178 40 101 20298732 1009902064 = (21112476, 1134852107) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 207 67 67 30 274 7 34 cML_o7 rIL_o7 1178 40 61 21112476 1134852107 = (21135512, 1139156009) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 207 67 67 30 274 7 34 cML_o7 rIL_o7 1178 40 21 21135512 1139156009 = (21135512, 1139156009) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 207 67 67 30 274 7 34 cML_o7 rIL_o7 1178 21 0 21135512 1139156009 = (21135512, 1139156009) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 207 67 67 30 274 7 = (21135512, 1139156009) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 67 + 274 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win3.lo win3.hi 1 (win3.ones 7) = true := by
  change rowCheck 2101 2400 1 ⟨152, 207, 67, 67, 30, 7, 168641⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Window 3, o8
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1062, 1098, 1133, 1167, 1200, 1232, 1263, 1293, 1322, 1350, 1377, 1403, 1428, 1452, 1475, 1497, 1518, 1538, 1557, 1575, 1592, 1608, 1623, 1637, 1650, 1662, 1673, 1683, 1692, 1700, 1707, 1713, 1718, 1722, 1725, 1727]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956, 991, 1026, 1062, 1098, 1135, 1172, 1210, 1248, 1287, 1326, 1366, 1406, 1447, 1488, 1530, 1572, 1615, 1658, 1702]
private theorem hMF_o8 : cFastB 82 82 35 341 82 82 = 1728 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1728 = 41 := by decide +kernel
private theorem hML_o8 : buildCMid 82 82 35 341 (nmin (259 + 1) 82) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 12 1728 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 259 82 82 35 = (378432, 56505744, 19918530) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 190 82 82 35 80 180 0 = 979548 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 190 82 82 35 80 100 979548 = 8344889 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 190 82 82 35 80 20 8344889 = 20567530 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 190 82 82 35 20 0 20567530 = 20838185 := by decide +kernel
private theorem hTR_o8 : triRankFastB 190 259 82 82 35 = 20838185 := by
  apply triRankFastB_of_chunk
  rw [show 259 + 1 = 80 + 180 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 180 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 259 82 82 35 341 12 41 cML_o8 rIL_o8 1728 40 383 0 0 = (1365301, 21847229) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 259 82 82 35 341 12 41 cML_o8 rIL_o8 1728 40 343 1365301 21847229 = (9506861, 184912770) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 259 82 82 35 341 12 41 cML_o8 rIL_o8 1728 40 303 9506861 184912770 = (22159335, 634129359) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 259 82 82 35 341 12 41 cML_o8 rIL_o8 1728 40 263 22159335 634129359 = (32266446, 1361824430) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 259 82 82 35 341 12 41 cML_o8 rIL_o8 1728 40 223 32266446 1361824430 = (39609966, 2181946070) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 259 82 82 35 341 12 41 cML_o8 rIL_o8 1728 40 183 39609966 2181946070 = (44188686, 2873466110) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 259 82 82 35 341 12 41 cML_o8 rIL_o8 1728 40 143 44188686 2873466110 = (46069411, 3228928073) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 259 82 82 35 341 12 41 cML_o8 rIL_o8 1728 40 103 46069411 3228928073 = (46262481, 3272105265) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 259 82 82 35 341 12 41 cML_o8 rIL_o8 1728 40 63 46262481 3272105265 = (46262481, 3272105265) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 259 82 82 35 341 12 41 cML_o8 rIL_o8 1728 40 23 46262481 3272105265 = (46262481, 3272105265) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 259 82 82 35 341 12 41 cML_o8 rIL_o8 1728 23 0 46262481 3272105265 = (46262481, 3272105265) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 259 82 82 35 341 12 = (46262481, 3272105265) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 82 + 341 = 40 + 383 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 383 = 40 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 343 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win3.lo win3.hi 1 (win3.ones 8) = true := by
  change rowCheck 2101 2400 1 ⟨190, 259, 82, 82, 35, 12, 41043⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Window 3, h0
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_h0 : cFastB 19 19 8 80 19 19 = 108 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem hML_h0 : buildCMid 19 19 8 80 (nmin (61 + 1) 19) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 108 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 61 19 19 8 = (5670, 198864, 68238) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 45 19 19 8 62 0 0 = 75884 := by decide +kernel
private theorem hTR_h0 : triRankFastB 45 61 19 19 8 = 75884 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 61 19 19 8 80 1 10 cML_h0 rIL_h0 108 40 59 0 0 = (130389, 1124860) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 61 19 19 8 80 1 10 cML_h0 rIL_h0 108 40 19 130389 1124860 = (184734, 2859726) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 61 19 19 8 80 1 10 cML_h0 rIL_h0 108 19 0 184734 2859726 = (184734, 2859726) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 61 19 19 8 80 1 = (184734, 2859726) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 19 + 80 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win3.lo win3.hi 2 (win3.h0) = true := by
  change rowCheck 2101 2400 2 ⟨45, 61, 19, 19, 8, 1, 77⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Window 3, h1
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748]
private theorem hMF_h1 : cFastB 53 52 24 219 52 53 = 749 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 749 = 27 := by decide +kernel
private theorem hML_h1 : buildCMid 53 52 24 219 (nmin (166 + 1) 52) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 749 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 166 53 52 24 = (105261, 10082267, 3590408) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 122 53 52 24 80 87 0 = 704892 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 122 53 52 24 80 7 704892 = 3726211 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 122 53 52 24 7 0 3726211 = 3736081 := by decide +kernel
private theorem hTR_h1 : triRankFastB 122 166 53 52 24 = 3736081 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 166 53 52 24 219 16 27 cML_h1 rIL_h1 749 40 232 0 0 = (788151, 15781050) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 166 53 52 24 219 16 27 cML_h1 rIL_h1 749 40 192 788151 15781050 = (3836582, 110334985) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 166 53 52 24 219 16 27 cML_h1 rIL_h1 749 40 152 3836582 110334985 = (5996282, 254998345) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 166 53 52 24 219 16 27 cML_h1 rIL_h1 749 40 112 5996282 254998345 = (6958207, 356157119) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 166 53 52 24 219 16 27 cML_h1 rIL_h1 749 40 72 6958207 356157119 = (7038776, 367271393) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 166 53 52 24 219 16 27 cML_h1 rIL_h1 749 40 32 7038776 367271393 = (7038776, 367271393) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 166 53 52 24 219 16 27 cML_h1 rIL_h1 749 32 0 7038776 367271393 = (7038776, 367271393) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 166 53 52 24 219 16 = (7038776, 367271393) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win3.lo win3.hi 2 (win3.h1) = true := by
  change rowCheck 2101 2400 2 ⟨122, 166, 53, 52, 24, 16, 152⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win3_ok : windowCheck win3 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
